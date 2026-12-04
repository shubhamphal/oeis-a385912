module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Closed Form, Diagonal Structure, and p-Adic Laws for OEIS A385912

For the bivariate formal power series `A(x, y) = sum_{n >= 1, k >= 0} T(n, k) x^n y^k` in
`Z[y][[x]]` defined by Paul D. Hanna's nested self-substitution functional equation (OEIS A385910)
`A(x, y) * A(x^2 + 2*x*y*A(x, y)^2, y) = A(x^3 + 3*x*y*A(x, y)^3, y)` with `A(x, y) = x + O(x^2)`,
OEIS A385912 is the unsigned first subdiagonal `a(n) = -T(n + 2, n)` for `n >= 1`.

We establish:
1. Unique existence and triangular support (`T(n, k) = 0` for `k >= n`) of `A(x, y)`, column `0`,
   the functional equation and exact `3`-smooth binomial formula for column `1` (OEIS A385911),
   and the Catalan row-sum identity `sum_{k=0}^{n-1} T(n, k) = C_{n-1}` (OEIS A000108).
2. Diagonal renormalization `D_m(t) = sum_{n >= 0} T(n + 1 + m, n) t^n`, the ternary-tree equation
   `D_0 = 1 + t D_0^3` and main-diagonal formula `(2n + 1) T(n + 1, n) = choose(3n, n)`
   (OEIS A001764), the algebraic first-subdiagonal identity
   `(1 - 3 t D_0^2) D_1 = -t D_0 (1 + 2 t D_0^2)^2`, exact closed forms
   `3(3n - 2) a(n) = (25n - 26) choose(3n - 2, n - 1)` for `n >= 2` (with `a(1) = 1`), first-order
   polynomial recurrence, strict positivity, two-sided growth bounds `6 a(n) < a(n + 1)` and
   `4 a(n + 1) < 27 a(n)` (`n >= 2`), ratio limit `27 / 4`, the explicit rational parameterization
   and binomial-sum formula for the second subdiagonal `D_2`, and rational parameterization with
   pole order at most `2m - 1` at `u = 1 / 2` for every subdiagonal `D_m` (`m >= 1`).
3. A universal all-prime Kummer valuation law for `v_p(a(n))`, `2`-adic valuation laws, the
   universal congruence `a(n) = choose(3n - 2, n - 1) (mod 4)`, a complete proof of Hanna's
   Fibbinary parity conjecture (`a(n)` is odd iff `n = 2m + 1` with `m` in OEIS A003714), the
   strict dichotomy `Odd(a(n)) \/ 4 | a(n)` (excluding `2 mod 4`), and the exact mod-`4` Fibbinary
   sign law.
4. Complete signed and unsigned resolutions of Hanna's two mod-`3` conjectures (involving powers
   of `3` and OEIS A038464), the exact four-stratum mod-`9` classification of all `n` with
   `3 nmid a(n)` (excluding `2, 5 mod 9`), the sharp universal supercongruence
   `a(3^k + 1) = 8 (mod 72)` with `gcd(a(4) - 8, a(10) - 8) = 72`, and the exact attained mod-`12`
   residue set `{0, 1, 3, 4, 7, 8, 9}`.
-/

@[expose] public section

namespace OeisA385912

/-! ## Section 1: Bivariate functional equation and triangle A385910 -/

/-- A bivariate formal power series `A(x, y)` in `Z[y][[x]]` satisfies Paul D. Hanna's functional
equation for OEIS A385910: `A(x, y) = x + O(x^2)` and
`A(x, y) * A(x^2 + 2*x*y*A(x, y)^2, y) = A(x^3 + 3*x*y*A(x, y)^3, y)`. -/
def IsOeisA385910Series (A : PowerSeries (Polynomial ℤ)) : Prop :=
  PowerSeries.coeff 0 A = 0 ∧
    PowerSeries.coeff 1 A = 1 ∧
    A * A.subst (PowerSeries.X ^ 2 +
        2 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 2) =
      A.subst (PowerSeries.X ^ 3 +
        3 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 3)

/-- The unsigned subdiagonal relation `z = a(n) = -T(n + 2, n)` of OEIS A385912, where `T(n, k)` is
the coefficient of `x^n * y^k` in the OEIS A385910 series `A(x, y)`. -/
def IsOeisA385912Term (n : ℕ) (z : ℤ) : Prop :=
  ∀ A : PowerSeries (Polynomial ℤ), IsOeisA385910Series A →
    z = -Polynomial.coeff (PowerSeries.coeff (n + 2) A) n

private noncomputable def x2Arg (A : PowerSeries (Polynomial ℤ)) :
    PowerSeries (Polynomial ℤ) :=
  PowerSeries.X ^ 2 + 2 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 2

private noncomputable def x3Arg (A : PowerSeries (Polynomial ℤ)) :
    PowerSeries (Polynomial ℤ) :=
  PowerSeries.X ^ 3 + 3 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 3

private theorem hasSubst_of_coeff_zero {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.coeff 0 f = 0) : PowerSeries.HasSubst f :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simpa using hf)

private theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {f : PowerSeries R} {r : ℕ}
    (hf : ∀ i < r, PowerSeries.coeff i f = 0) :
    ∀ d e : ℕ, e < r * d → PowerSeries.coeff e (f ^ d) = 0
  | 0, e, he => by simp at he
  | d + 1, e, he => by
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
      by_cases h1 : p.1 < r * d
      · rw [coeff_pow_eq_zero_of_lt hf d p.1 h1, zero_mul]
      · have h2 : p.2 < r := by
          have hmul : r * (d + 1) = r * d + r := Nat.mul_succ r d
          omega
        rw [hf p.2 h2, mul_zero]

private theorem coeff_pow_eq_leading {R : Type*} [CommRing R] {f : PowerSeries R} {r : ℕ}
    (hf : ∀ i < r, PowerSeries.coeff i f = 0) :
    ∀ d : ℕ, PowerSeries.coeff (r * d) (f ^ d) = (PowerSeries.coeff r f) ^ d
  | 0 => by simp
  | d + 1 => by
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul]
      have hmem : (r * d, r) ∈ Finset.antidiagonal (r * (d + 1)) := by
        rw [Finset.mem_antidiagonal, Nat.mul_succ]
      rw [Finset.sum_eq_single (r * d, r)]
      · rw [coeff_pow_eq_leading hf d]
      · intro p hp hne
        have hsum : p.1 + p.2 = r * d + r := by
          rw [← Nat.mul_succ]
          exact Finset.mem_antidiagonal.mp hp
        by_cases h1 : p.1 < r * d
        · rw [coeff_pow_eq_zero_of_lt hf d p.1 h1, zero_mul]
        · have h2 : p.2 < r := by
            rcases p with ⟨p1, p2⟩
            simp only [ne_eq, Prod.mk.injEq] at hne
            omega
          rw [hf p.2 h2, mul_zero]
      · intro hnot
        exact absurd hmem hnot

private theorem coeff_subst_eq_sum {R : Type*} [CommRing R] {b : PowerSeries R}
    (hb : PowerSeries.coeff 0 b = 0) (f : PowerSeries R) (e M : ℕ) (he : e < M) :
    PowerSeries.coeff e (f.subst b) =
      ∑ d ∈ Finset.range M, PowerSeries.coeff d f * PowerSeries.coeff e (b ^ d) := by
  have hbs : PowerSeries.HasSubst b := hasSubst_of_coeff_zero hb
  rw [PowerSeries.coeff_subst' hbs f e]
  have hsub : Function.support (fun d : ℕ =>
      PowerSeries.coeff d f • PowerSeries.coeff e (b ^ d)) ⊆ ↑(Finset.range M) := by
    intro d hd
    simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    have hlt : e < 1 * d := by omega
    have hz : PowerSeries.coeff e (b ^ d) = 0 :=
      coeff_pow_eq_zero_of_lt (r := 1) (fun i hi => by
        have hi0 : i = 0 := by omega
        simpa [hi0] using hb) d e hlt
    exact hd (by rw [hz, mul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_eq_mul]

private theorem coeff_pow_congr {R : Type*} [CommRing R] {f g : PowerSeries R} {r K : ℕ}
    (hf : ∀ i < r, PowerSeries.coeff i f = 0)
    (hg : ∀ i < r, PowerSeries.coeff i g = 0)
    (hfg : ∀ i < K, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ d e : ℕ, 1 ≤ d → e < K + r * (d - 1) →
      PowerSeries.coeff e (f ^ d) = PowerSeries.coeff e (g ^ d)
  | 0, _, hd, _ => by omega
  | 1, e, _, he => by
      simp only [Nat.sub_self, mul_zero, add_zero] at he
      simpa using hfg e he
  | d + 2, e, _, he => by
      rw [pow_succ f (d + 1), pow_succ g (d + 1), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hsum : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
      have hmul2 : r * (d + 2 - 1) = r * d + r := Nat.mul_succ r d
      have hmul1 : r * (d + 1) = r * d + r := Nat.mul_succ r d
      have hmul0 : r * (d + 1 - 1) = r * d := rfl
      have he' : e < K + r * d + r := by omega
      by_cases h1 : p.1 < r * (d + 1)
      · rw [coeff_pow_eq_zero_of_lt hf (d + 1) p.1 h1,
          coeff_pow_eq_zero_of_lt hg (d + 1) p.1 h1, zero_mul, zero_mul]
      · by_cases h2 : p.2 < r
        · rw [hf p.2 h2, hg p.2 h2, mul_zero, mul_zero]
        · have hp1 : p.1 < K + r * ((d + 1) - 1) := by omega
          have hp2 : p.2 < K := by omega
          rw [coeff_pow_congr hf hg hfg (d + 1) p.1 (by omega) hp1, hfg p.2 hp2]

private theorem coeff_C_mul_X_mul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) (i : ℕ) :
    PowerSeries.coeff i (PowerSeries.C c * PowerSeries.X * f) =
      if i = 0 then 0 else c * PowerSeries.coeff (i - 1) f := by
  cases i with
  | zero => simp [mul_assoc]
  | succ j => simp [mul_assoc, PowerSeries.coeff_succ_X_mul]

private theorem coeff_x2Arg_lt_two {A : PowerSeries (Polynomial ℤ)}
    (h0 : PowerSeries.coeff 0 A = 0) {i : ℕ} (hi : i < 2) :
    PowerSeries.coeff i (x2Arg A) = 0 := by
  have hA : ∀ j < 1, PowerSeries.coeff j A = 0 := fun j hj => by
    have hj0 : j = 0 := by omega
    simpa [hj0] using h0
  unfold x2Arg
  have h1 : PowerSeries.coeff i (PowerSeries.X ^ 2 : PowerSeries (Polynomial ℤ)) = 0 := by
    rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
  have h2 : PowerSeries.coeff i
      (2 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 2) = 0 := by
    have hrew : 2 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 2 =
        PowerSeries.C (2 * Polynomial.X) * PowerSeries.X * A ^ 2 := by
      simp [map_mul, map_ofNat]
    rw [hrew, coeff_C_mul_X_mul]
    split_ifs with hiz
    · rfl
    · rw [coeff_pow_eq_zero_of_lt hA 2 (i - 1) (by omega), mul_zero]
  rw [map_add, h1, h2, add_zero]

private theorem coeff_x2Arg_two {A : PowerSeries (Polynomial ℤ)}
    (h0 : PowerSeries.coeff 0 A = 0) :
    PowerSeries.coeff 2 (x2Arg A) = 1 := by
  have hA : ∀ j < 1, PowerSeries.coeff j A = 0 := fun j hj => by
    have hj0 : j = 0 := by omega
    simpa [hj0] using h0
  unfold x2Arg
  have hrew : 2 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 2 =
      PowerSeries.C (2 * Polynomial.X) * PowerSeries.X * A ^ 2 := by
    simp [map_mul, map_ofNat]
  rw [map_add, PowerSeries.coeff_X_pow, if_pos rfl, hrew, coeff_C_mul_X_mul,
    if_neg (by omega), coeff_pow_eq_zero_of_lt hA 2 1 (by omega), mul_zero, add_zero]

private theorem coeff_x3Arg_lt_three {A : PowerSeries (Polynomial ℤ)}
    (h0 : PowerSeries.coeff 0 A = 0) {i : ℕ} (hi : i < 3) :
    PowerSeries.coeff i (x3Arg A) = 0 := by
  have hA : ∀ j < 1, PowerSeries.coeff j A = 0 := fun j hj => by
    have hj0 : j = 0 := by omega
    simpa [hj0] using h0
  unfold x3Arg
  have h1 : PowerSeries.coeff i (PowerSeries.X ^ 3 : PowerSeries (Polynomial ℤ)) = 0 := by
    rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
  have hrew : 3 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 3 =
      PowerSeries.C (3 * Polynomial.X) * PowerSeries.X * A ^ 3 := by
    simp [map_mul, map_ofNat]
  rw [map_add, h1, zero_add, hrew, coeff_C_mul_X_mul]
  split_ifs with hiz
  · rfl
  · rw [coeff_pow_eq_zero_of_lt hA 3 (i - 1) (by omega), mul_zero]

private theorem coeff_x3Arg_three {A : PowerSeries (Polynomial ℤ)}
    (h0 : PowerSeries.coeff 0 A = 0) :
    PowerSeries.coeff 3 (x3Arg A) = 1 := by
  have hA : ∀ j < 1, PowerSeries.coeff j A = 0 := fun j hj => by
    have hj0 : j = 0 := by omega
    simpa [hj0] using h0
  unfold x3Arg
  have hrew : 3 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 3 =
      PowerSeries.C (3 * Polynomial.X) * PowerSeries.X * A ^ 3 := by
    simp [map_mul, map_ofNat]
  rw [map_add, PowerSeries.coeff_X_pow, if_pos rfl, hrew, coeff_C_mul_X_mul,
    if_neg (by omega), coeff_pow_eq_zero_of_lt hA 3 2 (by omega), mul_zero, add_zero]

private theorem coeff_x2Arg_congr {A B : PowerSeries (Polynomial ℤ)} {N : ℕ}
    (hA0 : PowerSeries.coeff 0 A = 0) (hB0 : PowerSeries.coeff 0 B = 0)
    (hAB : ∀ i < N, PowerSeries.coeff i A = PowerSeries.coeff i B)
    {i : ℕ} (hi : i < N + 2) :
    PowerSeries.coeff i (x2Arg A) = PowerSeries.coeff i (x2Arg B) := by
  have hA : ∀ j < 1, PowerSeries.coeff j A = 0 := fun j hj => by
    have hj0 : j = 0 := by omega
    simpa [hj0] using hA0
  have hB : ∀ j < 1, PowerSeries.coeff j B = 0 := fun j hj => by
    have hj0 : j = 0 := by omega
    simpa [hj0] using hB0
  unfold x2Arg
  have hrew : ∀ F : PowerSeries (Polynomial ℤ),
      2 * PowerSeries.C Polynomial.X * PowerSeries.X * F ^ 2 =
        PowerSeries.C (2 * Polynomial.X) * PowerSeries.X * F ^ 2 := fun _ => by
    simp [map_mul, map_ofNat]
  rw [map_add, map_add, hrew A, hrew B, coeff_C_mul_X_mul, coeff_C_mul_X_mul]
  split_ifs with hiz
  · rfl
  · rw [coeff_pow_congr hA hB hAB 2 (i - 1) (by omega) (by omega)]

private theorem coeff_x3Arg_congr {A B : PowerSeries (Polynomial ℤ)} {N : ℕ}
    (hA0 : PowerSeries.coeff 0 A = 0) (hB0 : PowerSeries.coeff 0 B = 0)
    (hAB : ∀ i < N, PowerSeries.coeff i A = PowerSeries.coeff i B)
    {i : ℕ} (hi : i < N + 3) :
    PowerSeries.coeff i (x3Arg A) = PowerSeries.coeff i (x3Arg B) := by
  have hA : ∀ j < 1, PowerSeries.coeff j A = 0 := fun j hj => by
    have hj0 : j = 0 := by omega
    simpa [hj0] using hA0
  have hB : ∀ j < 1, PowerSeries.coeff j B = 0 := fun j hj => by
    have hj0 : j = 0 := by omega
    simpa [hj0] using hB0
  unfold x3Arg
  have hrew : ∀ F : PowerSeries (Polynomial ℤ),
      3 * PowerSeries.C Polynomial.X * PowerSeries.X * F ^ 3 =
        PowerSeries.C (3 * Polynomial.X) * PowerSeries.X * F ^ 3 := fun _ => by
    simp [map_mul, map_ofNat]
  rw [map_add, map_add, hrew A, hrew B, coeff_C_mul_X_mul, coeff_C_mul_X_mul]
  split_ifs with hiz
  · rfl
  · rw [coeff_pow_congr hA hB hAB 3 (i - 1) (by omega) (by omega)]

private theorem coeff_subst_x2Arg_lt_two {A : PowerSeries (Polynomial ℤ)}
    (h0 : PowerSeries.coeff 0 A = 0) {j : ℕ} (hj : j < 2) :
    PowerSeries.coeff j (A.subst (x2Arg A)) = 0 := by
  have hx0 : PowerSeries.coeff 0 (x2Arg A) = 0 := coeff_x2Arg_lt_two h0 (by omega)
  rw [coeff_subst_eq_sum hx0 A j 2 hj]
  refine Finset.sum_eq_zero fun d _ => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [h0, zero_mul]
  · rw [coeff_pow_eq_zero_of_lt (fun i hi => coeff_x2Arg_lt_two h0 hi) d j (by omega), mul_zero]

private theorem coeff_subst_x2Arg_two {A : PowerSeries (Polynomial ℤ)}
    (h0 : PowerSeries.coeff 0 A = 0) (h1 : PowerSeries.coeff 1 A = 1) :
    PowerSeries.coeff 2 (A.subst (x2Arg A)) = 1 := by
  have hx0 : PowerSeries.coeff 0 (x2Arg A) = 0 := coeff_x2Arg_lt_two h0 (by omega)
  rw [coeff_subst_eq_sum hx0 A 2 3 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, zero_mul, zero_add, h1, one_mul, pow_one, coeff_x2Arg_two h0,
    coeff_pow_eq_zero_of_lt (fun i hi => coeff_x2Arg_lt_two h0 hi) 2 2 (by omega), mul_zero,
    add_zero]

private theorem coeff_step_congr {A B : PowerSeries (Polynomial ℤ)} {N : ℕ}
    (hA0 : PowerSeries.coeff 0 A = 0) (hA1 : PowerSeries.coeff 1 A = 1)
    (hB0 : PowerSeries.coeff 0 B = 0) (hB1 : PowerSeries.coeff 1 B = 1)
    (hAB : ∀ i < N, PowerSeries.coeff i A = PowerSeries.coeff i B) :
    PowerSeries.coeff (N + 2) (A.subst (x3Arg A)) =
        PowerSeries.coeff (N + 2) (B.subst (x3Arg B)) ∧
      PowerSeries.coeff (N + 2) (A * A.subst (x2Arg A)) - PowerSeries.coeff N A =
        PowerSeries.coeff (N + 2) (B * B.subst (x2Arg B)) - PowerSeries.coeff N B := by
  have hx2A : ∀ i < 2, PowerSeries.coeff i (x2Arg A) = 0 := fun i hi => coeff_x2Arg_lt_two hA0 hi
  have hx2B : ∀ i < 2, PowerSeries.coeff i (x2Arg B) = 0 := fun i hi => coeff_x2Arg_lt_two hB0 hi
  have hx3A : ∀ i < 3, PowerSeries.coeff i (x3Arg A) = 0 := fun i hi => coeff_x3Arg_lt_three hA0 hi
  have hx3B : ∀ i < 3, PowerSeries.coeff i (x3Arg B) = 0 := fun i hi => coeff_x3Arg_lt_three hB0 hi
  have hsub3 : PowerSeries.coeff (N + 2) (A.subst (x3Arg A)) =
      PowerSeries.coeff (N + 2) (B.subst (x3Arg B)) := by
    rw [coeff_subst_eq_sum (hx3A 0 (by omega)) A (N + 2) (N + 3) (by omega),
      coeff_subst_eq_sum (hx3B 0 (by omega)) B (N + 2) (N + 3) (by omega)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases d with _ | _ | d'
    · rw [hA0, hB0, zero_mul, zero_mul]
    · rw [hA1, hB1, one_mul, one_mul, pow_one, pow_one,
        coeff_x3Arg_congr hA0 hB0 hAB (by omega)]
    · by_cases hlt : N + 2 < 3 * (d' + 2)
      · rw [coeff_pow_eq_zero_of_lt hx3A (d' + 2) (N + 2) hlt,
          coeff_pow_eq_zero_of_lt hx3B (d' + 2) (N + 2) hlt, mul_zero, mul_zero]
      · rw [hAB (d' + 2) (by omega),
          coeff_pow_congr hx3A hx3B (fun i hi => coeff_x3Arg_congr hA0 hB0 hAB hi)
            (d' + 2) (N + 2) (by omega) (by omega)]
  have hsub2 : ∀ j ≤ N + 1, PowerSeries.coeff j (A.subst (x2Arg A)) =
      PowerSeries.coeff j (B.subst (x2Arg B)) := by
    intro j hj
    rw [coeff_subst_eq_sum (hx2A 0 (by omega)) A j (j + 1) (by omega),
      coeff_subst_eq_sum (hx2B 0 (by omega)) B j (j + 1) (by omega)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases d with _ | _ | d'
    · rw [hA0, hB0, zero_mul, zero_mul]
    · rw [hA1, hB1, one_mul, one_mul, pow_one, pow_one,
        coeff_x2Arg_congr hA0 hB0 hAB (by omega)]
    · by_cases hlt : j < 2 * (d' + 2)
      · rw [coeff_pow_eq_zero_of_lt hx2A (d' + 2) j hlt,
          coeff_pow_eq_zero_of_lt hx2B (d' + 2) j hlt, mul_zero, mul_zero]
      · rw [hAB (d' + 2) (by omega),
          coeff_pow_congr hx2A hx2B (fun i hi => coeff_x2Arg_congr hA0 hB0 hAB hi)
            (d' + 2) j (by omega) (by omega)]
  refine ⟨hsub3, ?_⟩
  have hmem : (N, 2) ∈ Finset.antidiagonal (N + 2) := Finset.mem_antidiagonal.mpr rfl
  have hsplit : ∀ F : PowerSeries (Polynomial ℤ),
      PowerSeries.coeff 0 F = 0 → PowerSeries.coeff 1 F = 1 →
      PowerSeries.coeff (N + 2) (F * F.subst (x2Arg F)) - PowerSeries.coeff N F =
        ∑ p ∈ (Finset.antidiagonal (N + 2)).erase (N, 2),
          PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 (F.subst (x2Arg F)) := by
    intro F hF0 hF1
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem,
      coeff_subst_x2Arg_two hF0 hF1, mul_one, add_sub_cancel_left]
  rw [hsplit A hA0 hA1, hsplit B hB0 hB1]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : p ≠ (N, 2) := (Finset.mem_erase.mp hp).1
  have hsum : p.1 + p.2 = N + 2 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
  by_cases hp1z : p.1 = 0
  · rw [hp1z, hA0, hB0, zero_mul, zero_mul]
  · by_cases hp2lt : p.2 < 2
    · rw [coeff_subst_x2Arg_lt_two hA0 hp2lt, coeff_subst_x2Arg_lt_two hB0 hp2lt,
        mul_zero, mul_zero]
    · have hp1lt : p.1 < N := by
        rcases p with ⟨p1, p2⟩
        simp only [ne_eq, Prod.mk.injEq] at hne
        omega
      have hp2le : p.2 ≤ N + 1 := by omega
      rw [hAB p.1 hp1lt, hsub2 p.2 hp2le]

/-- The `n`-th row polynomial `A_n(y) = sum_{k=0}^{n-1} T(n, k) y^k` of OEIS A385910, defined by
strong recursion from the coefficient of `x^{n + 2}` in Paul D. Hanna's functional equation. -/
noncomputable def oeisA385910Row : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      let B : PowerSeries (Polynomial ℤ) :=
        PowerSeries.mk fun i => if _ : i < m + 2 then oeisA385910Row i else 0
      PowerSeries.coeff (m + 4)
        (B.subst (PowerSeries.X ^ 3 +
            3 * PowerSeries.C Polynomial.X * PowerSeries.X * B ^ 3) -
          B * B.subst (PowerSeries.X ^ 2 +
            2 * PowerSeries.C Polynomial.X * PowerSeries.X * B ^ 2))
termination_by n => n

/-- The unique bivariate generating series `A(x, y)` in `Z[y][[x]]` of OEIS A385910. -/
noncomputable def oeisA385910Series : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk oeisA385910Row

/-- The coefficient `T(n, k) = [x^n y^k] A(x, y)` of Paul D. Hanna's triangle OEIS A385910. -/
noncomputable def oeisA385910 (n k : ℕ) : ℤ :=
  Polynomial.coeff (PowerSeries.coeff n oeisA385910Series) k

/-- The canonical series `oeisA385910Series` satisfies Paul D. Hanna's functional equation for
OEIS A385910. -/
theorem isOeisA385910Series_oeisA385910Series : IsOeisA385910Series oeisA385910Series := by
  have h0 : PowerSeries.coeff 0 oeisA385910Series = 0 := by simp [oeisA385910Series, oeisA385910Row]
  have h1 : PowerSeries.coeff 1 oeisA385910Series = 1 := by simp [oeisA385910Series, oeisA385910Row]
  refine ⟨h0, h1, PowerSeries.ext fun e => ?_⟩
  change PowerSeries.coeff e (oeisA385910Series * oeisA385910Series.subst (x2Arg oeisA385910Series))
    = PowerSeries.coeff e (oeisA385910Series.subst (x3Arg oeisA385910Series))
  have hx3 : ∀ i < 3, PowerSeries.coeff i (x3Arg oeisA385910Series) = 0 :=
    fun i hi => coeff_x3Arg_lt_three h0 hi
  rcases e with _ | _ | _ | _ | m
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_one, h0, zero_mul,
      coeff_subst_eq_sum (hx3 0 (by omega)) _ 0 1 (by omega), Finset.sum_range_one, h0, zero_mul]
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, h0, zero_mul, zero_add,
      coeff_subst_x2Arg_lt_two h0 (by omega), mul_zero,
      coeff_subst_eq_sum (hx3 0 (by omega)) _ 1 2 (by omega), Finset.sum_range_succ,
      Finset.sum_range_one, h0, zero_mul, zero_add, pow_one, hx3 1 (by omega), mul_zero]
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, zero_mul,
      coeff_subst_x2Arg_lt_two h0 (by omega), coeff_subst_x2Arg_lt_two h0 (by omega),
      mul_zero, mul_zero, add_zero, add_zero,
      coeff_subst_eq_sum (hx3 0 (by omega)) _ 2 3 (by omega), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, zero_mul, pow_one, hx3 2 (by omega),
      coeff_pow_eq_zero_of_lt hx3 2 2 (by omega), mul_zero, mul_zero, add_zero, add_zero]
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, zero_mul, zero_add, h1, one_mul, coeff_subst_x2Arg_two h0 h1,
      coeff_subst_x2Arg_lt_two h0 (by omega), coeff_subst_x2Arg_lt_two h0 (by omega),
      mul_zero, mul_zero, add_zero, add_zero,
      coeff_subst_eq_sum (hx3 0 (by omega)) _ 3 4 (by omega), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, zero_mul, zero_add,
      h1, one_mul, pow_one, coeff_x3Arg_three h0,
      coeff_pow_eq_zero_of_lt hx3 2 3 (by omega), coeff_pow_eq_zero_of_lt hx3 3 3 (by omega),
      mul_zero, mul_zero, add_zero, add_zero]
  · set B : PowerSeries (Polynomial ℤ) :=
      PowerSeries.mk fun i => if i < m + 2 then oeisA385910Row i else 0
    have hB0 : PowerSeries.coeff 0 B = 0 := by simp [B, oeisA385910Row]
    have hB1 : PowerSeries.coeff 1 B = 1 := by simp [B, oeisA385910Row]
    have hBN : PowerSeries.coeff (m + 2) B = 0 := by simp [B]
    have hAB : ∀ i < m + 2, PowerSeries.coeff i oeisA385910Series = PowerSeries.coeff i B := by
      intro i hi
      simp [oeisA385910Series, B, hi]
    obtain ⟨hs3, hs2⟩ := coeff_step_congr (N := m + 2) h0 h1 hB0 hB1 hAB
    have hrow : PowerSeries.coeff (m + 2) oeisA385910Series =
        PowerSeries.coeff (m + 4) (B.subst (x3Arg B) - B * B.subst (x2Arg B)) := by
      simp [oeisA385910Series, oeisA385910Row, x2Arg, x3Arg, B]
    rw [map_sub] at hrow
    rw [hBN, sub_zero] at hs2
    have heq : PowerSeries.coeff (m + 2 + 2)
          (oeisA385910Series * oeisA385910Series.subst (x2Arg oeisA385910Series)) =
        PowerSeries.coeff (m + 2 + 2) (oeisA385910Series.subst (x3Arg oeisA385910Series)) := by
      rw [hs3]
      calc PowerSeries.coeff (m + 2 + 2)
            (oeisA385910Series * oeisA385910Series.subst (x2Arg oeisA385910Series))
          = (PowerSeries.coeff (m + 2 + 2)
              (oeisA385910Series * oeisA385910Series.subst (x2Arg oeisA385910Series)) -
              PowerSeries.coeff (m + 2) oeisA385910Series) +
              PowerSeries.coeff (m + 2) oeisA385910Series := (sub_add_cancel _ _).symm
        _ = PowerSeries.coeff (m + 4) (B * B.subst (x2Arg B)) +
              (PowerSeries.coeff (m + 4) (B.subst (x3Arg B)) -
                PowerSeries.coeff (m + 4) (B * B.subst (x2Arg B))) := by
              rw [hs2, hrow]
        _ = PowerSeries.coeff (m + 4) (B.subst (x3Arg B)) := add_sub_cancel _ _
    exact heq

private theorem eq_of_isOeisA385910Series {A B : PowerSeries (Polynomial ℤ)}
    (hA : IsOeisA385910Series A) (hB : IsOeisA385910Series B) : A = B := by
  rcases hA with ⟨hA0, hA1, hAeq⟩
  rcases hB with ⟨hB0, hB1, hBeq⟩
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · rw [hA0, hB0]
    · rw [hA1, hB1]
    · obtain ⟨hs3, hs2⟩ := coeff_step_congr (N := m + 2) hA0 hA1 hB0 hB1 ih
      have hLHS : PowerSeries.coeff (m + 2 + 2) (A * A.subst (x2Arg A)) =
          PowerSeries.coeff (m + 2 + 2) (B * B.subst (x2Arg B)) := by
        have h1 : PowerSeries.coeff (m + 2 + 2) (A * A.subst (x2Arg A)) =
            PowerSeries.coeff (m + 2 + 2) (A.subst (x3Arg A)) :=
          congr_arg (PowerSeries.coeff (m + 2 + 2)) hAeq
        have h2 : PowerSeries.coeff (m + 2 + 2) (B * B.subst (x2Arg B)) =
            PowerSeries.coeff (m + 2 + 2) (B.subst (x3Arg B)) :=
          congr_arg (PowerSeries.coeff (m + 2 + 2)) hBeq
        rw [h1, h2, hs3]
      rw [hLHS] at hs2
      exact sub_right_inj.mp hs2

/-- There exists a unique formal power series `A(x, y)` in `Z[y][[x]]` satisfying Paul D. Hanna's
functional equation for OEIS A385910. -/
theorem existsUnique_isOeisA385910Series :
    ∃! A : PowerSeries (Polynomial ℤ), IsOeisA385910Series A :=
  ⟨oeisA385910Series, isOeisA385910Series_oeisA385910Series,
    fun _ hA => eq_of_isOeisA385910Series hA isOeisA385910Series_oeisA385910Series⟩

private def HasShift (s : ℕ) (F : PowerSeries (Polynomial ℤ)) : Prop :=
  ∀ i k : ℕ, i < k + s → Polynomial.coeff (PowerSeries.coeff i F) k = 0

private theorem hasShift_add {s : ℕ} {F G : PowerSeries (Polynomial ℤ)}
    (hF : HasShift s F) (hG : HasShift s G) : HasShift s (F + G) := by
  intro i k hik
  rw [map_add, Polynomial.coeff_add, hF i k hik, hG i k hik, add_zero]

private theorem hasShift_sub {s : ℕ} {F G : PowerSeries (Polynomial ℤ)}
    (hF : HasShift s F) (hG : HasShift s G) : HasShift s (F - G) := by
  intro i k hik
  rw [map_sub, Polynomial.coeff_sub, hF i k hik, hG i k hik, sub_zero]

private theorem hasShift_mul {s t : ℕ} {F G : PowerSeries (Polynomial ℤ)}
    (hF : HasShift s F) (hG : HasShift t G) : HasShift (s + t) (F * G) := by
  intro i k hik
  rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp_eq : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq_eq : q.1 + q.2 = k := Finset.mem_antidiagonal.mp hq
  by_cases h1 : p.1 < q.1 + s
  · rw [hF p.1 q.1 h1, zero_mul]
  · rw [hG p.2 q.2 (by omega), mul_zero]

private theorem hasShift_pow {s : ℕ} {F : PowerSeries (Polynomial ℤ)}
    (hF : HasShift s F) : ∀ d : ℕ, HasShift (s * d) (F ^ d)
  | 0 => by
      intro i k hik
      simp only [mul_zero, pow_zero] at hik ⊢
      rcases i with _ | i'
      · have hk : k ≠ 0 := by omega
        simp [Polynomial.coeff_one, hk]
      · simp
  | d + 1 => by
      rw [pow_succ, Nat.mul_succ]
      exact hasShift_mul (hasShift_pow hF d) hF

private theorem hasShift_X_pow (m : ℕ) :
    HasShift m (PowerSeries.X ^ m : PowerSeries (Polynomial ℤ)) := by
  intro i k hik
  rw [PowerSeries.coeff_X_pow]
  split_ifs with him
  · have hk : k ≠ 0 := by omega
    simp [Polynomial.coeff_one, hk]
  · simp

private theorem hasShift_const_mul_y_mul_X {s : ℕ} {F : PowerSeries (Polynomial ℤ)}
    (c : ℤ) (hF : HasShift s F) :
    HasShift s (PowerSeries.C (Polynomial.C c * Polynomial.X) * PowerSeries.X * F) := by
  intro i k hik
  rw [coeff_C_mul_X_mul]
  split_ifs with hiz
  · simp
  · rw [mul_assoc, Polynomial.coeff_C_mul]
    rcases k with _ | k'
    · simp
    · rw [Polynomial.coeff_X_mul, hF (i - 1) k' (by omega), mul_zero]

private theorem hasShift_subst {r : ℕ} (hr : 2 ≤ r) {B G : PowerSeries (Polynomial ℤ)}
    (hB0 : PowerSeries.coeff 0 B = 0) (hB : HasShift 1 B)
    (hG0 : PowerSeries.coeff 0 G = 0) (hG : HasShift r G) :
    HasShift r (B.subst G) := by
  intro i k hik
  rw [coeff_subst_eq_sum hG0 B i (i + 1) (by omega), Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d _ => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [hB0, zero_mul, Polynomial.coeff_zero]
  · rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_eq : q.1 + q.2 = k := Finset.mem_antidiagonal.mp hq
    by_cases h1 : d < q.1 + 1
    · rw [hB d q.1 h1, zero_mul]
    · have h2 : i < q.2 + r * d := by
        have hrd : r + (d - 1) ≤ r * d := by
          rcases d with _ | d'
          · omega
          · rw [Nat.mul_succ]
            have hle : d' ≤ r * d' := Nat.le_mul_of_pos_left d' (by omega)
            omega
        omega
      rw [hasShift_pow hG d i q.2 h2, mul_zero]

/-- The OEIS A385910 triangle is strictly lower-triangular in `(n, k)`: `T(n, k) = 0` whenever
`n <= k` (including row `0` and all entries on or above the diagonal `k = n`). -/
theorem oeisA385910_eq_zero_of_le {n k : ℕ} (h : n ≤ k) : oeisA385910 n k = 0 := by
  unfold oeisA385910 oeisA385910Series
  rw [PowerSeries.coeff_mk]
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases n with _ | _ | m
    · simp [oeisA385910Row]
    · have hk : k ≠ 0 := by omega
      simp [oeisA385910Row, Polynomial.coeff_one, hk]
    · set B : PowerSeries (Polynomial ℤ) :=
        PowerSeries.mk fun i => if i < m + 2 then oeisA385910Row i else 0
      have hB0 : PowerSeries.coeff 0 B = 0 := by simp [B, oeisA385910Row]
      have hB : HasShift 1 B := by
        intro i j hij
        simp only [B, PowerSeries.coeff_mk]
        split_ifs with hilt
        · exact ih i hilt (k := j) (by omega)
        · simp
      have hx2 : HasShift 2 (x2Arg B) := by
        unfold x2Arg
        have hrew : 2 * PowerSeries.C Polynomial.X * PowerSeries.X * B ^ 2 =
            PowerSeries.C (Polynomial.C 2 * Polynomial.X) * PowerSeries.X * B ^ 2 := by
          simp [map_mul, map_ofNat]
        rw [hrew]
        exact hasShift_add (hasShift_X_pow 2)
          (hasShift_const_mul_y_mul_X 2 (hasShift_pow hB 2))
      have hx3 : HasShift 3 (x3Arg B) := by
        unfold x3Arg
        have hrew : 3 * PowerSeries.C Polynomial.X * PowerSeries.X * B ^ 3 =
            PowerSeries.C (Polynomial.C 3 * Polynomial.X) * PowerSeries.X * B ^ 3 := by
          simp [map_mul, map_ofNat]
        rw [hrew]
        exact hasShift_add (hasShift_X_pow 3)
          (hasShift_const_mul_y_mul_X 3 (hasShift_pow hB 3))
      have hdiff : HasShift 3 (B.subst (x3Arg B) - B * B.subst (x2Arg B)) :=
        hasShift_sub
          (hasShift_subst (by omega) hB0 hB (coeff_x3Arg_lt_three hB0 (by omega)) hx3)
          (hasShift_mul hB
            (hasShift_subst (by omega) hB0 hB (coeff_x2Arg_lt_two hB0 (by omega)) hx2))
      have hrow : oeisA385910Row (m + 2) =
          PowerSeries.coeff (m + 4) (B.subst (x3Arg B) - B * B.subst (x2Arg B)) := by
        simp [oeisA385910Row, x2Arg, x3Arg, B]
      rw [hrow]
      exact hdiff (m + 4) k (by omega)

/-! ## Section 2: Column 0, column 1 (OEIS A385911), and Catalan row sums (OEIS A000108) -/

/-- The generating series `F(x) = sum_{m >= 1} T(m + 1, 1) x^m` of column `1` of OEIS A385910
(OEIS A385911). -/
noncomputable def oeisA385911Series : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else oeisA385910 (m + 1) 1

private theorem map_eval_func_eq (r : ℤ) :
    let Ar : PowerSeries ℤ :=
      PowerSeries.map (Polynomial.evalRingHom r) oeisA385910Series
    PowerSeries.coeff 0 Ar = 0 ∧
      PowerSeries.coeff 1 Ar = 1 ∧
      Ar * Ar.subst (PowerSeries.X ^ 2 + 2 * PowerSeries.C r * PowerSeries.X * Ar ^ 2) =
        Ar.subst (PowerSeries.X ^ 3 + 3 * PowerSeries.C r * PowerSeries.X * Ar ^ 3) := by
  intro Ar
  obtain ⟨h0, h1, heq⟩ := isOeisA385910Series_oeisA385910Series
  have hc0 : PowerSeries.coeff 0 Ar = 0 := by simp [Ar, h0]
  have hc1 : PowerSeries.coeff 1 Ar = 1 := by simp [Ar, h1]
  refine ⟨hc0, hc1, ?_⟩
  have hs2 : PowerSeries.HasSubst (x2Arg oeisA385910Series) :=
    hasSubst_of_coeff_zero (coeff_x2Arg_lt_two h0 (by omega))
  have hs3 : PowerSeries.HasSubst (x3Arg oeisA385910Series) :=
    hasSubst_of_coeff_zero (coeff_x3Arg_lt_three h0 (by omega))
  have hmap := congr_arg (PowerSeries.map (Polynomial.evalRingHom r)) heq
  change PowerSeries.map (Polynomial.evalRingHom r)
      (oeisA385910Series * oeisA385910Series.subst (x2Arg oeisA385910Series)) =
    PowerSeries.map (Polynomial.evalRingHom r)
      (oeisA385910Series.subst (x3Arg oeisA385910Series)) at hmap
  have hms2 : PowerSeries.map (Polynomial.evalRingHom r)
      (oeisA385910Series.subst (x2Arg oeisA385910Series)) =
      Ar.subst (PowerSeries.map (Polynomial.evalRingHom r) (x2Arg oeisA385910Series)) :=
    PowerSeries.map_subst (h := Polynomial.evalRingHom r) hs2 oeisA385910Series
  have hms3 : PowerSeries.map (Polynomial.evalRingHom r)
      (oeisA385910Series.subst (x3Arg oeisA385910Series)) =
      Ar.subst (PowerSeries.map (Polynomial.evalRingHom r) (x3Arg oeisA385910Series)) :=
    PowerSeries.map_subst (h := Polynomial.evalRingHom r) hs3 oeisA385910Series
  rw [map_mul, hms2, hms3] at hmap
  have hm2 : PowerSeries.map (Polynomial.evalRingHom r) (x2Arg oeisA385910Series) =
      PowerSeries.X ^ 2 + 2 * PowerSeries.C r * PowerSeries.X * Ar ^ 2 := by
    simp [x2Arg, Ar, map_ofNat]
  have hm3 : PowerSeries.map (Polynomial.evalRingHom r) (x3Arg oeisA385910Series) =
      PowerSeries.X ^ 3 + 3 * PowerSeries.C r * PowerSeries.X * Ar ^ 3 := by
    simp [x3Arg, Ar, map_ofNat]
  rw [hm2, hm3] at hmap
  exact hmap

private theorem univ_func_eq_unique (r : ℤ) {F G : PowerSeries ℤ}
    (hF0 : PowerSeries.coeff 0 F = 0) (hF1 : PowerSeries.coeff 1 F = 1)
    (hFeq : F * F.subst (PowerSeries.X ^ 2 + 2 * PowerSeries.C r * PowerSeries.X * F ^ 2) =
      F.subst (PowerSeries.X ^ 3 + 3 * PowerSeries.C r * PowerSeries.X * F ^ 3))
    (hG0 : PowerSeries.coeff 0 G = 0) (hG1 : PowerSeries.coeff 1 G = 1)
    (hGeq : G * G.subst (PowerSeries.X ^ 2 + 2 * PowerSeries.C r * PowerSeries.X * G ^ 2) =
      G.subst (PowerSeries.X ^ 3 + 3 * PowerSeries.C r * PowerSeries.X * G ^ 3)) :
    F = G := by
  let a2 : PowerSeries ℤ → PowerSeries ℤ := fun H =>
    PowerSeries.X ^ 2 + 2 * PowerSeries.C r * PowerSeries.X * H ^ 2
  let a3 : PowerSeries ℤ → PowerSeries ℤ := fun H =>
    PowerSeries.X ^ 3 + 3 * PowerSeries.C r * PowerSeries.X * H ^ 3
  have ha2_lt : ∀ {H : PowerSeries ℤ}, PowerSeries.coeff 0 H = 0 →
      ∀ i < 2, PowerSeries.coeff i (a2 H) = 0 := by
    intro H hH i hi
    have hHz : ∀ j < 1, PowerSeries.coeff j H = 0 := fun j hj => by
      have hj0 : j = 0 := by omega
      simpa [hj0] using hH
    have hrew : 2 * PowerSeries.C r * PowerSeries.X * H ^ 2 =
        PowerSeries.C (2 * r) * PowerSeries.X * H ^ 2 := by simp [map_mul, map_ofNat]
    simp only [a2, map_add, PowerSeries.coeff_X_pow, if_neg (show i ≠ 2 by omega), zero_add,
      hrew, coeff_C_mul_X_mul]
    split_ifs with hiz
    · rfl
    · rw [coeff_pow_eq_zero_of_lt hHz 2 (i - 1) (by omega), mul_zero]
  have ha2_two : ∀ {H : PowerSeries ℤ}, PowerSeries.coeff 0 H = 0 →
      PowerSeries.coeff 2 (a2 H) = 1 := by
    intro H hH
    have hHz : ∀ j < 1, PowerSeries.coeff j H = 0 := fun j hj => by
      have hj0 : j = 0 := by omega
      simpa [hj0] using hH
    have hrew : 2 * PowerSeries.C r * PowerSeries.X * H ^ 2 =
        PowerSeries.C (2 * r) * PowerSeries.X * H ^ 2 := by simp [map_mul, map_ofNat]
    simp only [a2, map_add, PowerSeries.coeff_X_pow, reduceIte, hrew, coeff_C_mul_X_mul,
      if_neg (show (2 : ℕ) ≠ 0 by omega),
      coeff_pow_eq_zero_of_lt hHz 2 1 (by omega), mul_zero, add_zero]
  have ha3_lt : ∀ {H : PowerSeries ℤ}, PowerSeries.coeff 0 H = 0 →
      ∀ i < 3, PowerSeries.coeff i (a3 H) = 0 := by
    intro H hH i hi
    have hHz : ∀ j < 1, PowerSeries.coeff j H = 0 := fun j hj => by
      have hj0 : j = 0 := by omega
      simpa [hj0] using hH
    have hrew : 3 * PowerSeries.C r * PowerSeries.X * H ^ 3 =
        PowerSeries.C (3 * r) * PowerSeries.X * H ^ 3 := by simp [map_mul, map_ofNat]
    simp only [a3, map_add, PowerSeries.coeff_X_pow, if_neg (show i ≠ 3 by omega), zero_add,
      hrew, coeff_C_mul_X_mul]
    split_ifs with hiz
    · rfl
    · rw [coeff_pow_eq_zero_of_lt hHz 3 (i - 1) (by omega), mul_zero]
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · rw [hF0, hG0]
    · rw [hF1, hG1]
    · set N := m + 2
      have hFz : ∀ j < 1, PowerSeries.coeff j F = 0 := fun j hj => by
        have hj0 : j = 0 := by omega
        simpa [hj0] using hF0
      have hGz : ∀ j < 1, PowerSeries.coeff j G = 0 := fun j hj => by
        have hj0 : j = 0 := by omega
        simpa [hj0] using hG0
      have ha2c : ∀ i < N + 2, PowerSeries.coeff i (a2 F) = PowerSeries.coeff i (a2 G) := by
        intro i hi
        have hrew : ∀ H : PowerSeries ℤ, 2 * PowerSeries.C r * PowerSeries.X * H ^ 2 =
            PowerSeries.C (2 * r) * PowerSeries.X * H ^ 2 := fun _ => by simp [map_mul, map_ofNat]
        simp only [a2, map_add, hrew, coeff_C_mul_X_mul]
        split_ifs with hiz
        · rfl
        · rw [coeff_pow_congr hFz hGz ih 2 (i - 1) (by omega) (by omega)]
      have ha3c : ∀ i < N + 3, PowerSeries.coeff i (a3 F) = PowerSeries.coeff i (a3 G) := by
        intro i hi
        have hrew : ∀ H : PowerSeries ℤ, 3 * PowerSeries.C r * PowerSeries.X * H ^ 3 =
            PowerSeries.C (3 * r) * PowerSeries.X * H ^ 3 := fun _ => by simp [map_mul, map_ofNat]
        simp only [a3, map_add, hrew, coeff_C_mul_X_mul]
        split_ifs with hiz
        · rfl
        · rw [coeff_pow_congr hFz hGz ih 3 (i - 1) (by omega) (by omega)]
      have hrhs : PowerSeries.coeff (N + 2) (F.subst (a3 F)) =
          PowerSeries.coeff (N + 2) (G.subst (a3 G)) := by
        rw [coeff_subst_eq_sum (ha3_lt hF0 0 (by omega)) F (N + 2) (N + 3) (by omega),
          coeff_subst_eq_sum (ha3_lt hG0 0 (by omega)) G (N + 2) (N + 3) (by omega)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rcases d with _ | _ | d'
        · rw [hF0, hG0, zero_mul, zero_mul]
        · rw [hF1, hG1, one_mul, one_mul, pow_one, pow_one, ha3c (N + 2) (by omega)]
        · by_cases hlt : N + 2 < 3 * (d' + 2)
          · rw [coeff_pow_eq_zero_of_lt (ha3_lt hF0) (d' + 2) (N + 2) hlt,
              coeff_pow_eq_zero_of_lt (ha3_lt hG0) (d' + 2) (N + 2) hlt, mul_zero, mul_zero]
          · rw [ih (d' + 2) (by omega),
              coeff_pow_congr (ha3_lt hF0) (ha3_lt hG0) ha3c (d' + 2) (N + 2)
                (by omega) (by omega)]
      have hsub2 : ∀ j ≤ N + 1,
          PowerSeries.coeff j (F.subst (a2 F)) = PowerSeries.coeff j (G.subst (a2 G)) := by
        intro j hj
        rw [coeff_subst_eq_sum (ha2_lt hF0 0 (by omega)) F j (j + 1) (by omega),
          coeff_subst_eq_sum (ha2_lt hG0 0 (by omega)) G j (j + 1) (by omega)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rcases d with _ | _ | d'
        · rw [hF0, hG0, zero_mul, zero_mul]
        · rw [hF1, hG1, one_mul, one_mul, pow_one, pow_one, ha2c j (by omega)]
        · by_cases hlt : j < 2 * (d' + 2)
          · rw [coeff_pow_eq_zero_of_lt (ha2_lt hF0) (d' + 2) j hlt,
              coeff_pow_eq_zero_of_lt (ha2_lt hG0) (d' + 2) j hlt, mul_zero, mul_zero]
          · rw [ih (d' + 2) (by omega),
              coeff_pow_congr (ha2_lt hF0) (ha2_lt hG0) ha2c (d' + 2) j (by omega) (by omega)]
      have hs2_lt : ∀ {H : PowerSeries ℤ}, PowerSeries.coeff 0 H = 0 →
          ∀ j < 2, PowerSeries.coeff j (H.subst (a2 H)) = 0 := by
        intro H hH j hj
        rw [coeff_subst_eq_sum (ha2_lt hH 0 (by omega)) H j 2 hj]
        refine Finset.sum_eq_zero fun d _ => ?_
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · rw [hH, zero_mul]
        · rw [coeff_pow_eq_zero_of_lt (ha2_lt hH) d j (by omega), mul_zero]
      have hs2_two : ∀ {H : PowerSeries ℤ}, PowerSeries.coeff 0 H = 0 →
          PowerSeries.coeff 1 H = 1 → PowerSeries.coeff 2 (H.subst (a2 H)) = 1 := by
        intro H hH0 hH1
        rw [coeff_subst_eq_sum (ha2_lt hH0 0 (by omega)) H 2 3 (by omega),
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
          hH0, zero_mul, zero_add, hH1, one_mul, pow_one, ha2_two hH0,
          coeff_pow_eq_zero_of_lt (ha2_lt hH0) 2 2 (by omega), mul_zero, add_zero]
      have hmem : (N, 2) ∈ Finset.antidiagonal (N + 2) := Finset.mem_antidiagonal.mpr rfl
      have hlhs : PowerSeries.coeff (N + 2) (F * F.subst (a2 F)) - PowerSeries.coeff N F =
          PowerSeries.coeff (N + 2) (G * G.subst (a2 G)) - PowerSeries.coeff N G := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem,
          hs2_two hF0 hF1, hs2_two hG0 hG1, mul_one, mul_one,
          add_sub_cancel_left, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p ≠ (N, 2) := (Finset.mem_erase.mp hp).1
        have hsum : p.1 + p.2 = N + 2 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
        by_cases hp1 : p.1 = 0
        · rw [hp1, hF0, hG0, zero_mul, zero_mul]
        · by_cases hp2 : p.2 < 2
          · rw [hs2_lt hF0 p.2 hp2, hs2_lt hG0 p.2 hp2, mul_zero, mul_zero]
          · have hp1lt : p.1 < N := by
              rcases p with ⟨p1, p2⟩
              simp only [ne_eq, Prod.mk.injEq] at hne
              omega
            rw [ih p.1 hp1lt, hsub2 p.2 (by omega)]
      have heq_fg : PowerSeries.coeff (N + 2) (F * F.subst (a2 F)) =
          PowerSeries.coeff (N + 2) (G * G.subst (a2 G)) := by
        calc PowerSeries.coeff (N + 2) (F * F.subst (a2 F))
            = PowerSeries.coeff (N + 2) (F.subst (a3 F)) :=
                congr_arg (PowerSeries.coeff (N + 2)) hFeq
          _ = PowerSeries.coeff (N + 2) (G.subst (a3 G)) := hrhs
          _ = PowerSeries.coeff (N + 2) (G * G.subst (a2 G)) :=
                (congr_arg (PowerSeries.coeff (N + 2)) hGeq).symm
      rw [heq_fg] at hlhs
      exact sub_right_inj.mp hlhs

/-- Column `0` of OEIS A385910: `T(1, 0) = 1` and `T(n, 0) = 0` for all `n != 1`. -/
theorem oeisA385910_col_zero (n : ℕ) : oeisA385910 n 0 = if n = 1 then 1 else 0 := by
  obtain ⟨hc0, hc1, hceq⟩ := map_eval_func_eq 0
  have hx0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℤ) = 0 := by simp
  have hx1 : PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℤ) = 1 := by simp
  have hxeq : (PowerSeries.X : PowerSeries ℤ) *
      (PowerSeries.X : PowerSeries ℤ).subst
        (PowerSeries.X ^ 2 + 2 * PowerSeries.C (0 : ℤ) * PowerSeries.X * PowerSeries.X ^ 2) =
      (PowerSeries.X : PowerSeries ℤ).subst
        (PowerSeries.X ^ 3 + 3 * PowerSeries.C (0 : ℤ) * PowerSeries.X * PowerSeries.X ^ 3) := by
    have hs2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℤ) :=
      hasSubst_of_coeff_zero (by simp)
    have hs3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : PowerSeries ℤ) :=
      hasSubst_of_coeff_zero (by simp)
    simp only [map_zero, mul_zero, zero_mul, add_zero, PowerSeries.subst_X hs2,
      PowerSeries.subst_X hs3]
    ring
  have hA0 : PowerSeries.map (Polynomial.evalRingHom 0) oeisA385910Series = PowerSeries.X :=
    univ_func_eq_unique 0 hc0 hc1 hceq hx0 hx1 hxeq
  have hn := congr_arg (PowerSeries.coeff n) hA0
  simp only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, PowerSeries.coeff_X] at hn
  simpa [oeisA385910, Polynomial.coeff_zero_eq_eval_zero] using hn

/-- Paul D. Hanna's functional equation for column `1` of OEIS A385910 (OEIS A385911):
`F(x) = x - F(x^2) + F(x^3)` for `F(x) = sum_{m >= 1} T(m + 1, 1) x^m`. -/
theorem oeisA385911Series_functional_eq :
    oeisA385911Series =
      PowerSeries.X - oeisA385911Series.subst (PowerSeries.X ^ 2) +
        oeisA385911Series.subst (PowerSeries.X ^ 3) := by
  have col0 : ∀ i : ℕ, Polynomial.coeff (PowerSeries.coeff i oeisA385910Series) 0 =
      if i = 1 then 1 else 0 := oeisA385910_col_zero
  have col1_subst : ∀ (k : ℕ) (hk : 2 ≤ k) (G : PowerSeries (Polynomial ℤ)),
      PowerSeries.coeff 0 G = 0 →
      (∀ i : ℕ, Polynomial.coeff (PowerSeries.coeff i G) 0 = if i = k then 1 else 0) →
      (∀ i : ℕ, Polynomial.coeff (PowerSeries.coeff i G) 1 = if i = k + 1 then (k : ℤ) else 0) →
      ∀ m : ℕ, 1 ≤ m →
        Polynomial.coeff (PowerSeries.coeff (m + k) (oeisA385910Series.subst G)) 1 =
          (if m = 1 then (k : ℤ) else 0) +
            PowerSeries.coeff m (oeisA385911Series.subst (PowerSeries.X ^ k)) := by
    intro k hk G hG0 hGc0 hGc1 m hm
    have hpow0 : ∀ d i : ℕ, Polynomial.coeff (PowerSeries.coeff i (G ^ d)) 0 =
        if i = k * d then 1 else 0 := by
      intro d
      induction d with
      | zero =>
        intro i
        rcases i with _ | i'
        · simp
        · simp
      | succ d ih =>
        intro i
        rw [pow_succ, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
          ← Polynomial.coeff_zero_eq_eval_zero, ih, hGc0]
        by_cases hi : i = k * (d + 1)
        · subst hi
          have hmem : (k * d, k) ∈ Finset.antidiagonal (k * (d + 1)) := by
            rw [Finset.mem_antidiagonal, Nat.mul_succ]
          rw [if_pos rfl, Finset.sum_eq_single (k * d, k)]
          · simp
          · intro p hp hne
            have hs : p.1 + p.2 = k * d + k := by
              rw [← Nat.mul_succ]
              exact Finset.mem_antidiagonal.mp hp
            split_ifs with h1 h2
            · exact absurd (Prod.ext h1 h2) hne
            · simp
            · simp
            · simp
          · intro hnot
            exact absurd hmem hnot
        · rw [if_neg hi]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hs : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
          split_ifs with h1 h2
          · exfalso
            apply hi
            rw [Nat.mul_succ]
            omega
          · simp
          · simp
          · simp
    have hpow1_zero : ∀ d i : ℕ, 2 ≤ d →
        Polynomial.coeff (PowerSeries.coeff i (G ^ d)) 1 =
          if i = k * d + 1 then (d : ℤ) * (k : ℤ) else 0 := by
      intro d
      induction d with
      | zero => intro _ hd; omega
      | succ d ih =>
        intro i hd
        rw [pow_succ, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
        have hstep : ∀ p : ℕ × ℕ,
            Polynomial.coeff (PowerSeries.coeff p.1 (G ^ d) * PowerSeries.coeff p.2 G) 1 =
              (if p.1 = k * d then (1 : ℤ) else 0) *
                  (if p.2 = k + 1 then (k : ℤ) else 0) +
                (if p.1 = k * d + 1 then (d : ℤ) * (k : ℤ) else 0) *
                  (if p.2 = k then (1 : ℤ) else 0) := by
          intro p
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_range_succ, Finset.sum_range_one, hpow0 d p.1, hGc1 p.2, hGc0 p.2]
          rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
          · simp [hGc1 p.1]
          · rw [ih p.1 hd2]
        simp_rw [hstep, Finset.sum_add_distrib]
        have hs1 : (∑ p ∈ Finset.antidiagonal i,
            (if p.1 = k * d then (1 : ℤ) else 0) * (if p.2 = k + 1 then (k : ℤ) else 0)) =
            if i = k * (d + 1) + 1 then (k : ℤ) else 0 := by
          by_cases hi : i = k * (d + 1) + 1
          · subst hi
            have hmem : (k * d, k + 1) ∈ Finset.antidiagonal (k * (d + 1) + 1) := by
              rw [Finset.mem_antidiagonal, Nat.mul_succ]
              omega
            rw [if_pos rfl, Finset.sum_eq_single (k * d, k + 1)]
            · simp
            · intro p hp hne
              have hs : p.1 + p.2 = k * d + k + 1 := by
                rw [← Nat.mul_succ]
                exact Finset.mem_antidiagonal.mp hp
              split_ifs with h1 h2
              · exact absurd (Prod.ext h1 h2) hne
              · simp
              · simp
              · simp
            · intro hnot
              exact absurd hmem hnot
          · rw [if_neg hi]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hs : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
            split_ifs with h1 h2
            · exfalso
              apply hi
              rw [Nat.mul_succ]
              omega
            · simp
            · simp
            · simp
        have hs2 : (∑ p ∈ Finset.antidiagonal i,
            (if p.1 = k * d + 1 then (d : ℤ) * (k : ℤ) else 0) *
              (if p.2 = k then (1 : ℤ) else 0)) =
            if i = k * (d + 1) + 1 then (d : ℤ) * (k : ℤ) else 0 := by
          by_cases hi : i = k * (d + 1) + 1
          · subst hi
            have hmem : (k * d + 1, k) ∈ Finset.antidiagonal (k * (d + 1) + 1) := by
              rw [Finset.mem_antidiagonal, Nat.mul_succ]
              omega
            rw [if_pos rfl, Finset.sum_eq_single (k * d + 1, k)]
            · simp
            · intro p hp hne
              have hs : p.1 + p.2 = k * d + k + 1 := by
                rw [← Nat.mul_succ]
                exact Finset.mem_antidiagonal.mp hp
              split_ifs with h1 h2
              · exact absurd (Prod.ext h1 h2) hne
              · simp
              · simp
              · simp
            · intro hnot
              exact absurd hmem hnot
          · rw [if_neg hi]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hs : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
            split_ifs with h1 h2
            · exfalso
              apply hi
              rw [Nat.mul_succ]
              omega
            · simp
            · simp
            · simp
        rw [hs1, hs2]
        split_ifs with hi
        · push_cast
          ring
        · simp
    rw [coeff_subst_eq_sum hG0 oeisA385910Series (m + k) (m + k + 1) (by omega),
      Polynomial.finsetSum_coeff]
    have hterm : ∀ d ∈ Finset.range (m + k + 1),
        Polynomial.coeff
          (PowerSeries.coeff d oeisA385910Series * PowerSeries.coeff (m + k) (G ^ d)) 1 =
          (if d = 1 then (if m = 1 then (k : ℤ) else 0) else 0) +
            (if 2 ≤ d ∧ m + k = k * d then oeisA385910 d 1 else 0) := by
      intro d _
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one, col0 d, hpow0 d (m + k)]
      change (if d = 1 then (1 : ℤ) else 0) *
            Polynomial.coeff (PowerSeries.coeff (m + k) (G ^ d)) 1 +
          oeisA385910 d 1 * (if m + k = k * d then 1 else 0) = _
      rcases d with _ | _ | d'
      · simp [oeisA385910_eq_zero_of_le]
      · have heq1 : (m + k = k + 1) ↔ (m = 1) := by omega
        have heq0 : ¬ (m + k = k * 1) := by omega
        simp [hGc1, heq1, oeisA385910_eq_zero_of_le]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hfirst : (∑ d ∈ Finset.range (m + k + 1),
        if d = 1 then (if m = 1 then (k : ℤ) else 0) else 0) =
        if m = 1 then (k : ℤ) else 0 := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
    rw [hfirst]
    congr 1
    rw [PowerSeries.coeff_subst_X_pow (by omega)]
    by_cases hdvd : k ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hq : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hm
        · omega
      rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q (by omega)]
      have hqmem : q + 1 ∈ Finset.range (k * q + k + 1) := by
        rw [Finset.mem_range]
        have hkq : q ≤ k * q := Nat.le_mul_of_pos_left q (by omega)
        omega
      rw [Finset.sum_eq_single (q + 1)]
      · have hcond : 2 ≤ q + 1 ∧ k * q + k = k * (q + 1) := ⟨by omega, by ring⟩
        rw [if_pos hcond, oeisA385911Series, PowerSeries.coeff_mk,
          if_neg (show q ≠ 0 by omega)]
        rfl
      · intro d _ hne
        rw [if_neg]
        rintro ⟨_, heq⟩
        have hmul : k * (q + 1) = k * d := by linarith
        exact hne (Nat.eq_of_mul_eq_mul_left (by omega) hmul).symm
      · intro hnot
        exact absurd hqmem hnot
    · have hdvd' : ¬ k ∣ m := hdvd
      rw [if_neg hdvd']
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg]
      rintro ⟨hd2, heq⟩
      apply hdvd'
      refine ⟨d - 1, ?_⟩
      have hmul : k * d = k * (d - 1) + k := by
        cases d with
        | zero => omega
        | succ d1 => simp [Nat.mul_succ]
      omega
  have hA0 : PowerSeries.coeff 0 oeisA385910Series = 0 :=
    isOeisA385910Series_oeisA385910Series.1
  have hx2c0 : ∀ i : ℕ, Polynomial.coeff (PowerSeries.coeff i (x2Arg oeisA385910Series)) 0 =
      if i = 2 then 1 else 0 := by
    intro i
    unfold x2Arg
    have hrew : 2 * PowerSeries.C Polynomial.X * PowerSeries.X * oeisA385910Series ^ 2 =
        PowerSeries.C (Polynomial.C 2 * Polynomial.X) * PowerSeries.X *
          oeisA385910Series ^ 2 := by simp [map_mul, map_ofNat]
    rw [map_add, Polynomial.coeff_add, PowerSeries.coeff_X_pow, hrew, coeff_C_mul_X_mul]
    by_cases h1 : i = 2
    · subst h1; simp [mul_assoc]
    · by_cases h2 : i = 0 <;> simp [h1, h2, mul_assoc]
  have hx2c1 : ∀ i : ℕ, Polynomial.coeff (PowerSeries.coeff i (x2Arg oeisA385910Series)) 1 =
      if i = 3 then (2 : ℤ) else 0 := by
    intro i
    unfold x2Arg
    have hrew : 2 * PowerSeries.C Polynomial.X * PowerSeries.X * oeisA385910Series ^ 2 =
        PowerSeries.C (Polynomial.C 2 * Polynomial.X) * PowerSeries.X *
          oeisA385910Series ^ 2 := by simp [map_mul, map_ofNat]
    rw [map_add, Polynomial.coeff_add, PowerSeries.coeff_X_pow, hrew, coeff_C_mul_X_mul]
    have hfirst : Polynomial.coeff (if i = 2 then (1 : Polynomial ℤ) else 0) 1 = 0 := by
      by_cases hi2 : i = 2 <;> simp [hi2, Polynomial.coeff_one]
    rw [hfirst, zero_add]
    by_cases hiz : i = 0
    · subst hiz; simp
    · rw [if_neg hiz, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        sq, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
        ← Polynomial.coeff_zero_eq_eval_zero, col0]
      by_cases hi3 : i = 3
      · subst hi3
        rw [if_pos rfl, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp
      · rw [if_neg hi3]
        suffices hz : (∑ p ∈ Finset.antidiagonal (i - 1),
            (if p.1 = 1 then (1 : ℤ) else 0) * (if p.2 = 1 then 1 else 0)) = 0 by
          rw [hz, mul_zero]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hs : p.1 + p.2 = i - 1 := Finset.mem_antidiagonal.mp hp
        split_ifs <;> omega
  have hx3c0 : ∀ i : ℕ, Polynomial.coeff (PowerSeries.coeff i (x3Arg oeisA385910Series)) 0 =
      if i = 3 then 1 else 0 := by
    intro i
    unfold x3Arg
    have hrew : 3 * PowerSeries.C Polynomial.X * PowerSeries.X * oeisA385910Series ^ 3 =
        PowerSeries.C (Polynomial.C 3 * Polynomial.X) * PowerSeries.X *
          oeisA385910Series ^ 3 := by simp [map_mul, map_ofNat]
    rw [map_add, Polynomial.coeff_add, PowerSeries.coeff_X_pow, hrew, coeff_C_mul_X_mul]
    by_cases h1 : i = 3
    · subst h1; simp [mul_assoc]
    · by_cases h2 : i = 0 <;> simp [h1, h2, mul_assoc]
  have hx3c1 : ∀ i : ℕ, Polynomial.coeff (PowerSeries.coeff i (x3Arg oeisA385910Series)) 1 =
      if i = 4 then (3 : ℤ) else 0 := by
    intro i
    unfold x3Arg
    have hrew : 3 * PowerSeries.C Polynomial.X * PowerSeries.X * oeisA385910Series ^ 3 =
        PowerSeries.C (Polynomial.C 3 * Polynomial.X) * PowerSeries.X *
          oeisA385910Series ^ 3 := by simp [map_mul, map_ofNat]
    rw [map_add, Polynomial.coeff_add, PowerSeries.coeff_X_pow, hrew, coeff_C_mul_X_mul]
    have hfirst : Polynomial.coeff (if i = 3 then (1 : Polynomial ℤ) else 0) 1 = 0 := by
      by_cases hi3 : i = 3 <;> simp [hi3, Polynomial.coeff_one]
    rw [hfirst, zero_add]
    by_cases hiz : i = 0
    · subst hiz; simp
    · rw [if_neg hiz, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hcube : Polynomial.coeff (PowerSeries.coeff (i - 1) (oeisA385910Series ^ 3)) 0 =
          if i = 4 then 1 else 0 := by
        have hmap := congr_arg (fun F => PowerSeries.coeff (i - 1) (F ^ 3))
          (show PowerSeries.map (Polynomial.evalRingHom 0) oeisA385910Series = PowerSeries.X from
            PowerSeries.ext fun n => by
              simpa [oeisA385910, Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_X]
                using col0 n)
        rw [← map_pow, PowerSeries.coeff_map, Polynomial.coe_evalRingHom,
          ← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_X_pow] at hmap
        have heq4 : (i - 1 = 3) ↔ (i = 4) := by omega
        simpa [heq4] using hmap
      rw [hcube]
      split_ifs <;> simp
  refine PowerSeries.ext fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · have hF0 : PowerSeries.coeff 0 oeisA385911Series = 0 := by simp [oeisA385911Series]
    simp [map_add, map_sub, PowerSeries.coeff_subst_X_pow, hF0]
  · have hm : 1 ≤ m := by omega
    have hfeq := congr_arg (fun F => Polynomial.coeff (PowerSeries.coeff (m + 3) F) 1)
      isOeisA385910Series_oeisA385910Series.2.2
    change Polynomial.coeff (PowerSeries.coeff (m + 3)
        (oeisA385910Series * oeisA385910Series.subst (x2Arg oeisA385910Series))) 1 =
      Polynomial.coeff (PowerSeries.coeff (m + 3)
        (oeisA385910Series.subst (x3Arg oeisA385910Series))) 1 at hfeq
    rw [col1_subst 3 (by omega) _ (coeff_x3Arg_lt_three hA0 (by omega)) hx3c0 hx3c1 m hm] at hfeq
    have hs2c0 : ∀ j : ℕ, Polynomial.coeff
        (PowerSeries.coeff j (oeisA385910Series.subst (x2Arg oeisA385910Series))) 0 =
        if j = 2 then 1 else 0 := by
      intro j
      have h0map : PowerSeries.map (Polynomial.evalRingHom 0) oeisA385910Series =
          PowerSeries.X := PowerSeries.ext fun n => by
        simpa [oeisA385910, Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_X] using col0 n
      have hsub : PowerSeries.map (Polynomial.evalRingHom 0)
          (oeisA385910Series.subst (x2Arg oeisA385910Series)) =
          (PowerSeries.map (Polynomial.evalRingHom 0) oeisA385910Series).subst
            (PowerSeries.map (Polynomial.evalRingHom 0) (x2Arg oeisA385910Series)) :=
        PowerSeries.map_subst (h := Polynomial.evalRingHom 0)
          (hasSubst_of_coeff_zero (coeff_x2Arg_lt_two hA0 (by omega))) oeisA385910Series
      have hj := congr_arg (PowerSeries.coeff j) hsub
      rw [PowerSeries.coeff_map, Polynomial.coe_evalRingHom,
        ← Polynomial.coeff_zero_eq_eval_zero, h0map] at hj
      have hx2m : PowerSeries.map (Polynomial.evalRingHom 0) (x2Arg oeisA385910Series) =
          PowerSeries.X ^ 2 := PowerSeries.ext fun n => by
        simpa [Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_X_pow] using hx2c0 n
      rw [hx2m, PowerSeries.subst_X (hasSubst_of_coeff_zero (by simp)),
        PowerSeries.coeff_X_pow] at hj
      exact hj
    rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff] at hfeq
    have hlhs : (∑ p ∈ Finset.antidiagonal (m + 3),
        Polynomial.coeff (PowerSeries.coeff p.1 oeisA385910Series *
          PowerSeries.coeff p.2 (oeisA385910Series.subst (x2Arg oeisA385910Series))) 1) =
        Polynomial.coeff
          (PowerSeries.coeff (m + 2) (oeisA385910Series.subst (x2Arg oeisA385910Series))) 1 +
          oeisA385910 (m + 1) 1 := by
      have hterm : ∀ p ∈ Finset.antidiagonal (m + 3),
          Polynomial.coeff (PowerSeries.coeff p.1 oeisA385910Series *
            PowerSeries.coeff p.2 (oeisA385910Series.subst (x2Arg oeisA385910Series))) 1 =
            (if p.1 = 1 then Polynomial.coeff
              (PowerSeries.coeff p.2 (oeisA385910Series.subst (x2Arg oeisA385910Series))) 1
              else 0) +
            (if p.2 = 2 then oeisA385910 p.1 1 else 0) := by
        intro p _
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_one, col0 p.1, hs2c0 p.2]
        change (if p.1 = 1 then (1 : ℤ) else 0) * _ +
            oeisA385910 p.1 1 * (if p.2 = 2 then 1 else 0) = _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · have hmem : (1, m + 2) ∈ Finset.antidiagonal (m + 3) :=
          Finset.mem_antidiagonal.mpr (by omega)
        rw [Finset.sum_eq_single (1, m + 2)]
        · simp
        · intro p hp hne
          have hs : p.1 + p.2 = m + 3 := Finset.mem_antidiagonal.mp hp
          rw [if_neg]
          intro hp1
          exact hne (Prod.ext hp1 (by omega))
        · intro hnot
          exact absurd hmem hnot
      · have hmem : (m + 1, 2) ∈ Finset.antidiagonal (m + 3) :=
          Finset.mem_antidiagonal.mpr (by omega)
        rw [Finset.sum_eq_single (m + 1, 2)]
        · simp
        · intro p hp hne
          have hs : p.1 + p.2 = m + 3 := Finset.mem_antidiagonal.mp hp
          rw [if_neg]
          intro hp2
          exact hne (Prod.ext (by omega) hp2)
        · intro hnot
          exact absurd hmem hnot
    rw [hlhs, col1_subst 2 (by omega) _ (coeff_x2Arg_lt_two hA0 (by omega)) hx2c0 hx2c1 m hm]
      at hfeq
    have hFm : PowerSeries.coeff m oeisA385911Series = oeisA385910 (m + 1) 1 := by
      simp [oeisA385911Series, hm0]
    have hXm : PowerSeries.coeff m (PowerSeries.X : PowerSeries ℤ) =
        if m = 1 then 1 else 0 := by simp [PowerSeries.coeff_X]
    rw [map_add, map_sub, hFm, hXm]
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [if_pos rfl, if_pos rfl] at hfeq
      have hs2z : PowerSeries.coeff 1
          (oeisA385911Series.subst ((PowerSeries.X : PowerSeries ℤ) ^ 2)) = 0 := by
        rw [coeff_subst_eq_sum (by simp) _ 1 2 (by omega), Finset.sum_range_succ,
          Finset.sum_range_one]
        simp [oeisA385911Series, sq, PowerSeries.coeff_X]
      have hs3z : PowerSeries.coeff 1
          (oeisA385911Series.subst ((PowerSeries.X : PowerSeries ℤ) ^ 3)) = 0 := by
        rw [coeff_subst_eq_sum (by simp) _ 1 2 (by omega), Finset.sum_range_succ,
          Finset.sum_range_one]
        simp [oeisA385911Series, PowerSeries.coeff_X_pow]
      rw [if_pos rfl, hs2z, hs3z]
      rw [hs2z, hs3z] at hfeq
      push_cast at hfeq
      linarith
    · rw [if_neg hm1, if_neg hm1] at hfeq
      rw [if_neg hm1]
      linarith

/-- Paul D. Hanna's `3`-smooth binomial formula for column `1` of OEIS A385910 (OEIS A385911):
for every `m >= 1`, `T(m + 1, 1) = (-1)^b * choose(b + c, b)` when `m = 2^b * 3^c`, and `0` when
`m` has a prime factor other than `2` and `3`. -/
theorem oeisA385910_col_one (m : ℕ) (hm : 1 ≤ m) :
    oeisA385910 (m + 1) 1 =
      if m = 2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m then
        (-1 : ℤ) ^ padicValNat 2 m *
          (Nat.choose (padicValNat 2 m + padicValNat 3 m) (padicValNat 2 m) : ℤ)
      else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hstep := congr_arg (PowerSeries.coeff m) oeisA385911Series_functional_eq
    simp only [map_add, map_sub, oeisA385911Series, PowerSeries.coeff_mk,
      if_neg (show m ≠ 0 by omega), PowerSeries.coeff_X,
      PowerSeries.coeff_subst_X_pow (show (2 : ℕ) ≠ 0 by omega),
      PowerSeries.coeff_subst_X_pow (show (3 : ℕ) ≠ 0 by omega),
      Algebra.algebraMap_self, RingHom.id_apply] at hstep
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simpa using hstep
    · have hX : (if m = 1 then (1 : ℤ) else 0) = 0 := if_neg (by omega)
      rw [hX, zero_sub] at hstep
      have hm_ne : m ≠ 0 := by omega
      have hv2_div2 : 2 ∣ m → padicValNat 2 m = padicValNat 2 (m / 2) + 1 ∧
          padicValNat 3 m = padicValNat 3 (m / 2) ∧
          (m = 2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m ↔
            m / 2 = 2 ^ padicValNat 2 (m / 2) * 3 ^ padicValNat 3 (m / 2)) := by
        intro hd
        rcases hd with ⟨q, rfl⟩
        have hq : q ≠ 0 := by omega
        have hdiv : 2 * q / 2 = q := Nat.mul_div_cancel_left q (by omega)
        rw [hdiv]
        have hv2 : padicValNat 2 (2 * q) = padicValNat 2 q + 1 := by
          rw [padicValNat.mul (by omega) hq, padicValNat.self (by omega), add_comm]
        have hv3 : padicValNat 3 (2 * q) = padicValNat 3 q := by
          rw [padicValNat.mul (by omega) hq,
            padicValNat.eq_zero_of_not_dvd (by omega), zero_add]
        refine ⟨hv2, hv3, ?_⟩
        rw [hv2, hv3, pow_succ', mul_assoc]
        exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (by omega) h, fun h => congr_arg (2 * ·) h⟩
      have hv3_div3 : 3 ∣ m → padicValNat 2 m = padicValNat 2 (m / 3) ∧
          padicValNat 3 m = padicValNat 3 (m / 3) + 1 ∧
          (m = 2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m ↔
            m / 3 = 2 ^ padicValNat 2 (m / 3) * 3 ^ padicValNat 3 (m / 3)) := by
        intro hd
        rcases hd with ⟨q, rfl⟩
        have hq : q ≠ 0 := by omega
        have hdiv : 3 * q / 3 = q := Nat.mul_div_cancel_left q (by omega)
        rw [hdiv]
        have hv2 : padicValNat 2 (3 * q) = padicValNat 2 q := by
          rw [padicValNat.mul (by omega) hq,
            padicValNat.eq_zero_of_not_dvd (by omega), zero_add]
        have hv3 : padicValNat 3 (3 * q) = padicValNat 3 q + 1 := by
          rw [padicValNat.mul (by omega) hq, padicValNat.self (by omega), add_comm]
        refine ⟨hv2, hv3, ?_⟩
        rw [hv2, hv3, pow_succ', ← mul_assoc, mul_comm (2 ^ padicValNat 2 q) 3, mul_assoc]
        exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (by omega) h, fun h => congr_arg (3 * ·) h⟩
      by_cases h2 : 2 ∣ m <;> by_cases h3 : 3 ∣ m
      · obtain ⟨hv2, hv3, hiff2⟩ := hv2_div2 h2
        obtain ⟨hw2, hw3, hiff3⟩ := hv3_div3 h3
        rw [if_pos h2, if_neg (show m / 2 ≠ 0 by omega), ih (m / 2) (by omega) (by omega),
          if_pos h3, if_neg (show m / 3 ≠ 0 by omega),
          ih (m / 3) (by omega) (by omega)] at hstep
        simp only [← hiff2, ← hiff3] at hstep
        rw [hstep]
        split_ifs with hsm
        · set b := padicValNat 2 (m / 2)
          set c := padicValNat 3 (m / 3)
          rw [hv2, hw3, ← hv3, hw3, ← hw2, hv2]
          have hch : Nat.choose (b + 1 + (c + 1)) (b + 1) =
              Nat.choose (b + (c + 1)) b + Nat.choose (b + 1 + c) (b + 1) := by
            have hsum : b + 1 + (c + 1) = (b + c + 1) + 1 := by omega
            have hs1 : b + (c + 1) = b + c + 1 := by omega
            have hs2 : b + 1 + c = b + c + 1 := by omega
            rw [hsum, hs1, hs2, Nat.choose_succ_succ]
          rw [hch, Nat.cast_add, pow_succ]
          ring
        · ring
      · obtain ⟨hv2, hv3, hiff2⟩ := hv2_div2 h2
        have hv3z : padicValNat 3 m = 0 := padicValNat.eq_zero_of_not_dvd h3
        rw [if_pos h2, if_neg (show m / 2 ≠ 0 by omega), ih (m / 2) (by omega) (by omega),
          if_neg h3, add_zero] at hstep
        simp only [← hiff2] at hstep
        rw [hstep]
        split_ifs with hsm
        · have hv3z' : padicValNat 3 (m / 2) = 0 := by omega
          rw [hv2, hv3z, hv3z', add_zero, add_zero, Nat.choose_self, Nat.choose_self, pow_succ]
          ring
        · ring
      · obtain ⟨hw2, hw3, hiff3⟩ := hv3_div3 h3
        have hv2z : padicValNat 2 m = 0 := padicValNat.eq_zero_of_not_dvd h2
        rw [if_neg h2, neg_zero, zero_add, if_pos h3, if_neg (show m / 3 ≠ 0 by omega),
          ih (m / 3) (by omega) (by omega)] at hstep
        simp only [← hiff3] at hstep
        rw [hstep]
        split_ifs with hsm
        · have hv2z' : padicValNat 2 (m / 3) = 0 := by omega
          rw [hv2z, hv2z', Nat.choose_zero_right, Nat.choose_zero_right]
        · rfl
      · have hv2z : padicValNat 2 m = 0 := padicValNat.eq_zero_of_not_dvd h2
        have hv3z : padicValNat 3 m = 0 := padicValNat.eq_zero_of_not_dvd h3
        rw [if_neg h2, if_neg h3, neg_zero, add_zero] at hstep
        rw [hstep, if_neg]
        rw [hv2z, hv3z, pow_zero, pow_zero, mul_one]
        omega

private theorem catalan_series_unique {Y F G : PowerSeries ℤ}
    (hF0 : PowerSeries.coeff 0 F = 0) (hG0 : PowerSeries.coeff 0 G = 0)
    (hF : F = Y + F ^ 2) (hG : G = Y + G ^ 2) : F = G := by
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · rw [hF0, hG0]
    · have h1 := congr_arg (PowerSeries.coeff (m + 1)) hF
      have h2 := congr_arg (PowerSeries.coeff (m + 1)) hG
      rw [h1, h2, map_add, map_add, sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hs : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, hF0, hG0, zero_mul, zero_mul]
      · by_cases hp2 : p.2 = 0
        · rw [hp2, hF0, hG0, mul_zero, mul_zero]
        · rw [ih p.1 (by omega), ih p.2 (by omega)]

/-- Paul D. Hanna's Catalan row-sum identity for OEIS A385910 (OEIS A000108): for every `n >= 1`,
`sum_{k = 0}^{n - 1} T(n, k) = C_{n - 1}`. -/
theorem sum_oeisA385910_eq_catalan (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, oeisA385910 n k = (catalan (n - 1) : ℤ) := by
  let Cser : PowerSeries ℤ :=
    PowerSeries.mk fun i => if i = 0 then 0 else (catalan (i - 1) : ℤ)
  have hC0 : PowerSeries.coeff 0 Cser = 0 := by simp [Cser]
  have hC1 : PowerSeries.coeff 1 Cser = 1 := by simp [Cser, catalan_zero]
  have hCeq : Cser = PowerSeries.X + Cser ^ 2 := by
    refine PowerSeries.ext fun i => ?_
    rcases i with _ | _ | m
    · simp [map_add, sq, PowerSeries.coeff_mul, hC0]
    · rw [map_add, PowerSeries.coeff_X, if_pos rfl, hC1, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_one, hC0, zero_mul, mul_zero, add_zero, add_zero]
    · rw [map_add, PowerSeries.coeff_X, if_neg (by omega), zero_add, sq, PowerSeries.coeff_mul]
      simp only [Cser, PowerSeries.coeff_mk, if_neg (show m + 2 ≠ 0 by omega),
        show m + 2 - 1 = m + 1 by omega]
      let g : ℕ → ℤ := fun a => if a = 0 then 0 else (catalan (a - 1) : ℤ)
      change ((catalan (m + 1) : ℕ) : ℤ) = ∑ p ∈ Finset.antidiagonal (m + 2), g p.1 * g p.2
      have hl : ((catalan (m + 1) : ℕ) : ℤ) =
          ∑ j ∈ Finset.range (m + 1), (catalan j : ℤ) * (catalan (m - j) : ℤ) := by
        rw [catalan_succ', Nat.cast_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        exact Finset.sum_congr rfl fun j _ => Nat.cast_mul _ _
      have hr : (∑ p ∈ Finset.antidiagonal (m + 2), g p.1 * g p.2) =
          ∑ j ∈ Finset.range (m + 1), g (j + 1) * g (m + 2 - (j + 1)) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => g a * g b),
          Finset.sum_range_succ', show g 0 = 0 from rfl, zero_mul, add_zero,
          Finset.sum_range_succ, Nat.sub_self, show g 0 = 0 from rfl, mul_zero, add_zero]
      rw [hl, hr]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < m + 1 := Finset.mem_range.mp hj
      simp only [g, if_neg (show j + 1 ≠ 0 by omega),
        if_neg (show m + 2 - (j + 1) ≠ 0 by omega),
        Nat.add_sub_cancel, show m + 2 - (j + 1) - 1 = m - j by omega]
  have hXeq : (PowerSeries.X : PowerSeries ℤ) = Cser - Cser ^ 2 := eq_sub_of_add_eq hCeq.symm
  let Y2 : PowerSeries ℤ := PowerSeries.X ^ 2 + 2 * PowerSeries.C 1 * PowerSeries.X * Cser ^ 2
  let Y3 : PowerSeries ℤ := PowerSeries.X ^ 3 + 3 * PowerSeries.C 1 * PowerSeries.X * Cser ^ 3
  have hY2_0 : PowerSeries.coeff 0 Y2 = 0 := by simp [Y2]
  have hY3_0 : PowerSeries.coeff 0 Y3 = 0 := by simp [Y3]
  have hs2 : PowerSeries.HasSubst Y2 := hasSubst_of_coeff_zero hY2_0
  have hs3 : PowerSeries.HasSubst Y3 := hasSubst_of_coeff_zero hY3_0
  have hsub2 : Cser.subst Y2 = Cser ^ 2 := by
    refine catalan_series_unique (Y := Y2) ?_ ?_ ?_ ?_
    · rw [coeff_subst_eq_sum hY2_0 Cser 0 1 (by omega), Finset.sum_range_one, hC0, zero_mul]
    · simp [sq, PowerSeries.coeff_mul, hC0]
    · have h := congr_arg (PowerSeries.subst Y2) hCeq
      rwa [PowerSeries.subst_add hs2, PowerSeries.subst_X hs2, PowerSeries.subst_pow hs2] at h
    · simp only [Y2, map_one, mul_one, hXeq]
      ring
  have hsub3 : Cser.subst Y3 = Cser ^ 3 := by
    refine catalan_series_unique (Y := Y3) ?_ ?_ ?_ ?_
    · rw [coeff_subst_eq_sum hY3_0 Cser 0 1 (by omega), Finset.sum_range_one, hC0, zero_mul]
    · simp [pow_succ, PowerSeries.coeff_mul, hC0]
    · have h := congr_arg (PowerSeries.subst Y3) hCeq
      rwa [PowerSeries.subst_add hs3, PowerSeries.subst_X hs3, PowerSeries.subst_pow hs3] at h
    · simp only [Y3, map_one, mul_one, hXeq]
      ring
  obtain ⟨hA0, hA1, hAeq⟩ := map_eval_func_eq 1
  have hAC : PowerSeries.map (Polynomial.evalRingHom 1) oeisA385910Series = Cser :=
    univ_func_eq_unique 1 hA0 hA1 hAeq hC0 hC1 (by
      change Cser * Cser.subst Y2 = Cser.subst Y3
      rw [hsub2, hsub3]
      ring)
  have hn_eq := congr_arg (PowerSeries.coeff n) hAC
  simp only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, Cser, PowerSeries.coeff_mk,
    if_neg (show n ≠ 0 by omega)] at hn_eq
  rw [← hn_eq, Polynomial.eval_eq_sum_range' (n := n)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [oeisA385910]
  · have hdeg : (PowerSeries.coeff n oeisA385910Series).natDegree ≤ n - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
        oeisA385910_eq_zero_of_le (by omega)
    omega

/-! ## Section 3: Diagonal renormalization, Lagrange inversion, and exact closed forms -/

/-- The `m`-th subdiagonal generating series `D_m(t) = sum_{n >= 0} T(n + 1 + m, n) t^n` of
OEIS A385910 (`m = 0` is the main diagonal OEIS A001764; `m = 1` is the signed first subdiagonal
`-A385912`; `m = 2` is the second subdiagonal). -/
noncomputable def oeisA385910DiagSeries (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => oeisA385910 (n + 1 + m) n

/-- The rational-in-`u` ternary parameter series `t(u) = u * (1 + u)^{-3}` in `Z[[u]]`, satisfying
`(1 + u)^3 * t(u) = u` and `D_0(t(u)) = 1 + u`. -/
noncomputable def ternaryParamSeries : PowerSeries ℤ :=
  PowerSeries.X * (PowerSeries.mk fun k => (-1 : ℤ) ^ k) ^ 3

/-- The exact unsigned sequence `a(n)` of OEIS A385912 (`a(0) = 0`, `a(1) = 1`, and
`a(n) = (25n - 26) * choose(3n - 2, n - 1) / (3 * (3n - 2))` for `n >= 2`). -/
def oeisA385912 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else (25 * n - 26) * Nat.choose (3 * n - 2) (n - 1) / (3 * (3 * n - 2))

/-- The ordinary generating series `sum_{n >= 1} a(n) t^n` of OEIS A385912. -/
noncomputable def oeisA385912Series : PowerSeries ℤ :=
  PowerSeries.mk fun n => (oeisA385912 n : ℤ)

/-- The degree-`8` irreducible numerator factor
`Q_8(u) = 1 + 2u + 9u^2 + 73u^3 + 41u^4 - 189u^5 + 79u^6 + 52u^7 + 12u^8` of the rational
parameterization `D_2(t(u)) = u * (1 + 3u) * Q_8(u) / ((1 + u)^7 * (1 - 2u)^3)` of the second
subdiagonal of OEIS A385910. -/
noncomputable def secondSubdiagNumerPoly : Polynomial ℤ :=
  1 + 2 * Polynomial.X + 9 * Polynomial.X ^ 2 + 73 * Polynomial.X ^ 3 +
    41 * Polynomial.X ^ 4 - 189 * Polynomial.X ^ 5 + 79 * Polynomial.X ^ 6 +
    52 * Polynomial.X ^ 7 + 12 * Polynomial.X ^ 8

/-- The ten integer coefficients `[1, 5, 15, 100, 260, -66, -488, 289, 168, 36]` of the expanded
numerator `(1 + 3u) * Q_8(u)` governing the exact binomial-sum formula for `T(n + 3, n)`. -/
def secondSubdiagCoeff : ℕ → ℤ
  | 0 => 1
  | 1 => 5
  | 2 => 15
  | 3 => 100
  | 4 => 260
  | 5 => -66
  | 6 => -488
  | 7 => 289
  | 8 => 168
  | 9 => 36
  | _ => 0

private noncomputable def diagBiv : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk oeisA385910DiagSeries

private noncomputable def s2Biv : PowerSeries (PowerSeries ℤ) :=
  1 + 2 * PowerSeries.C PowerSeries.X * diagBiv ^ 2

private noncomputable def s3Biv : PowerSeries (PowerSeries ℤ) :=
  1 + 3 * PowerSeries.C PowerSeries.X * diagBiv ^ 3

private def IsDiagMatch (s : ℕ) (F : PowerSeries (Polynomial ℤ))
    (H : PowerSeries (PowerSeries ℤ)) : Prop :=
  HasShift s F ∧
    ∀ m n : ℕ, Polynomial.coeff (PowerSeries.coeff (n + s + m) F) n =
      PowerSeries.coeff n (PowerSeries.coeff m H)

private theorem isDiagMatch_diagBiv : IsDiagMatch 1 oeisA385910Series diagBiv := by
  refine ⟨fun i k hik => oeisA385910_eq_zero_of_le (by omega), fun m n => ?_⟩
  simp [diagBiv, oeisA385910DiagSeries, oeisA385910]

private theorem isDiagMatch_mul {s t : ℕ} {F G : PowerSeries (Polynomial ℤ)}
    {H K : PowerSeries (PowerSeries ℤ)}
    (hF : IsDiagMatch s F H) (hG : IsDiagMatch t G K) :
    IsDiagMatch (s + t) (F * G) (H * K) := by
  refine ⟨hasShift_mul hF.1 hG.1, fun m n => ?_⟩
  rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul]
  rw [PowerSeries.coeff_mul, map_sum]
  simp_rw [PowerSeries.coeff_mul]
  symm
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero
    (fun (x : Σ _ : ℕ × ℕ, ℕ × ℕ) _ _ =>
      (⟨(x.2.1 + s + x.1.1, x.2.2 + t + x.1.2), (x.2.1, x.2.2)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ))
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨m1, m2⟩, ⟨n1, n2⟩⟩ hx _
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · rintro ⟨⟨m1, m2⟩, ⟨n1, n2⟩⟩ _ _ ⟨⟨m1', m2'⟩, ⟨n1', n2'⟩⟩ _ _ heq
    dsimp only at heq
    obtain ⟨h12, h34⟩ := Sigma.mk.inj heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj h12
    obtain ⟨h3, h4⟩ := Prod.mk.inj (eq_of_heq h34)
    subst h3
    subst h4
    have hm1 : m1 = m1' := by omega
    have hm2 : m2 = m2' := by omega
    subst hm1; subst hm2; rfl
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hy hne
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    have h1 : q1 + s ≤ p1 := by
      by_contra hlt
      exact hne (by rw [hF.1 p1 q1 (by omega), zero_mul])
    have h2 : q2 + t ≤ p2 := by
      by_contra hlt
      exact hne (by rw [hG.1 p2 q2 (by omega), mul_zero])
    have hpq : p1 + p2 = n + (s + t) + m := hy.1
    have hqq : q1 + q2 = n := hy.2
    have hm12 : p1 - (q1 + s) + (p2 - (q2 + t)) = m := by omega
    have hr1 : q1 + s + (p1 - (q1 + s)) = p1 := by omega
    have hr2 : q2 + t + (p2 - (q2 + t)) = p2 := by omega
    refine ⟨⟨(p1 - (q1 + s), p2 - (q2 + t)), (q1, q2)⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hm12,
        Finset.mem_antidiagonal.mpr hqq⟩, ?_, ?_⟩
    · intro hz
      apply hne
      dsimp only at hz
      rw [← hF.2 (p1 - (q1 + s)) q1, ← hG.2 (p2 - (q2 + t)) q2, hr1, hr2] at hz
      exact hz
    · dsimp only
      exact Sigma.ext (Prod.ext hr1 hr2) (heq_of_eq rfl)
  · rintro ⟨⟨m1, m2⟩, ⟨n1, n2⟩⟩ _ _
    rw [← hF.2 m1 n1, ← hG.2 m2 n2]

private theorem isDiagMatch_pow {s : ℕ} {F : PowerSeries (Polynomial ℤ)}
    {H : PowerSeries (PowerSeries ℤ)} (hF : IsDiagMatch s F H) :
    ∀ d : ℕ, IsDiagMatch (s * d) (F ^ d) (H ^ d)
  | 0 => by
      simp only [mul_zero, pow_zero]
      refine ⟨hasShift_pow hF.1 0, fun m n => ?_⟩
      rcases m with _ | m' <;> rcases n with _ | n' <;> simp
  | d + 1 => by
      rw [pow_succ, pow_succ, Nat.mul_succ]
      exact isDiagMatch_mul (isDiagMatch_pow hF d) hF

private theorem isDiagMatch_xArg (c : ℕ) {F : PowerSeries (Polynomial ℤ)}
    {H : PowerSeries (PowerSeries ℤ)} (hF : IsDiagMatch c F H) :
    IsDiagMatch c
      (PowerSeries.X ^ c +
        PowerSeries.C (Polynomial.C (c : ℤ) * Polynomial.X) * PowerSeries.X * F)
      (1 + PowerSeries.C (PowerSeries.C (c : ℤ) * PowerSeries.X) * H) := by
  refine ⟨hasShift_add (hasShift_X_pow c) (hasShift_const_mul_y_mul_X c hF.1), fun m n => ?_⟩
  rw [map_add, Polynomial.coeff_add, PowerSeries.coeff_X_pow, coeff_C_mul_X_mul,
    map_add, map_add, PowerSeries.coeff_C_mul]
  have h1 : Polynomial.coeff (if n + c + m = c then (1 : Polynomial ℤ) else 0) n =
      PowerSeries.coeff n (PowerSeries.coeff m (1 : PowerSeries (PowerSeries ℤ))) := by
    rcases m with _ | m'
    · rcases n with _ | n'
      · simp
      · simp
    · rcases n with _ | n'
      · simp
      · simp [show n' + 1 + c + (m' + 1) ≠ c by omega]
  rw [h1]
  congr 1
  rcases n with _ | n'
  · split_ifs with hz
    · simp
    · simp [mul_assoc]
  · rw [if_neg (by omega), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      show n' + 1 + c + m - 1 = n' + c + m by omega, hF.2 m n']

private theorem isDiagMatch_s2 : IsDiagMatch 2 (x2Arg oeisA385910Series) s2Biv := by
  have h := isDiagMatch_xArg 2 (isDiagMatch_pow isDiagMatch_diagBiv 2)
  have h1 : PowerSeries.X ^ 2 +
      PowerSeries.C (Polynomial.C ((2 : ℕ) : ℤ) * Polynomial.X) * PowerSeries.X *
        oeisA385910Series ^ 2 = x2Arg oeisA385910Series := by
    simp [x2Arg, map_mul, map_ofNat]
  have h2 : (1 : PowerSeries (PowerSeries ℤ)) +
      PowerSeries.C (PowerSeries.C ((2 : ℕ) : ℤ) * PowerSeries.X) * diagBiv ^ 2 = s2Biv := by
    simp [s2Biv, map_mul, map_ofNat]
  rwa [h1, h2] at h

private theorem isDiagMatch_s3 : IsDiagMatch 3 (x3Arg oeisA385910Series) s3Biv := by
  have h := isDiagMatch_xArg 3 (isDiagMatch_pow isDiagMatch_diagBiv 3)
  have h1 : PowerSeries.X ^ 3 +
      PowerSeries.C (Polynomial.C ((3 : ℕ) : ℤ) * Polynomial.X) * PowerSeries.X *
        oeisA385910Series ^ 3 = x3Arg oeisA385910Series := by
    simp [x3Arg, map_mul, map_ofNat]
  have h2 : (1 : PowerSeries (PowerSeries ℤ)) +
      PowerSeries.C (PowerSeries.C ((3 : ℕ) : ℤ) * PowerSeries.X) * diagBiv ^ 3 = s3Biv := by
    simp [s3Biv, map_mul, map_ofNat]
  rwa [h1, h2] at h

private theorem coeff_X_pow_mul_gen {R : Type*} [CommRing R] (k i : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff i (PowerSeries.X ^ k * f) =
      if k ≤ i then PowerSeries.coeff (i - k) f else 0 := by
  by_cases hk : k ≤ i
  · rw [if_pos hk]
    have hi : i = i - k + k := by omega
    conv_lhs => rw [hi, PowerSeries.coeff_X_pow_mul]
  · rw [if_neg hk, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hs : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]

private noncomputable def diagSubstTrunc (r m : ℕ)
    (S : PowerSeries (PowerSeries ℤ)) : PowerSeries (PowerSeries ℤ) :=
  ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
    if (r - 1) * a + r * b ≤ m then
      PowerSeries.C (PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a) *
        (PowerSeries.X ^ ((r - 1) * a + r * b) * S ^ (a + 1 + b))
    else 0

private theorem diag_subst_coeff {r : ℕ} (hr : 2 ≤ r) {G : PowerSeries (Polynomial ℤ)}
    {S : PowerSeries (PowerSeries ℤ)} (hG0 : PowerSeries.coeff 0 G = 0)
    (hGS : IsDiagMatch r G S) (m : ℕ) :
    PowerSeries.mk (fun n =>
      Polynomial.coeff (PowerSeries.coeff (n + r + m) (oeisA385910Series.subst G)) n) =
      PowerSeries.coeff m (diagSubstTrunc r m S) := by
  have hA0 : PowerSeries.coeff 0 oeisA385910Series = 0 :=
    isOeisA385910Series_oeisA385910Series.1
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mk,
    coeff_subst_eq_sum hG0 oeisA385910Series (n + r + m) (n + r + m + 1) (by omega),
    Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul]
  unfold diagSubstTrunc
  rw [map_sum, map_sum]
  simp_rw [map_sum, Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero
    (fun x _ _ => (⟨x.1 + 1 + x.2, (x.1, n - x.1)⟩ : Σ _ : ℕ, ℕ × ℕ))
    ?_ ?_ ?_ ?_
  · intro x hx hne
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx ⊢
    have hcond : (r - 1) * x.1 + r * x.2 ≤ m ∧ x.1 ≤ n := by
      by_contra hnot
      apply hne
      by_cases h1 : (r - 1) * x.1 + r * x.2 ≤ m
      · have h2 : ¬ x.1 ≤ n := fun h => hnot ⟨h1, h⟩
        rw [if_pos h1, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
          coeff_X_pow_mul_gen, if_neg h2, mul_zero]
      · simp [h1]
    have ha : x.1 ≤ (r - 1) * x.1 := Nat.le_mul_of_pos_left x.1 (by omega)
    have hb : x.2 ≤ r * x.2 := Nat.le_mul_of_pos_left x.2 (by omega)
    exact ⟨by omega, by omega⟩
  · rintro ⟨a1, b1⟩ _ _ ⟨a2, b2⟩ _ _ heq
    dsimp only at heq
    obtain ⟨h1, h2⟩ := Sigma.mk.inj heq
    obtain ⟨ha, _⟩ := Prod.mk.inj (eq_of_heq h2)
    subst ha
    have hb : b1 = b2 := by omega
    subst hb
    rfl
  · rintro ⟨d, ⟨a, q2⟩⟩ hy hne
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hy
    have haq : a + q2 = n := hy.2
    have hd1 : a + 1 ≤ d := by
      by_contra hlt
      exact hne (by rw [show Polynomial.coeff (PowerSeries.coeff d oeisA385910Series) a = 0
        from oeisA385910_eq_zero_of_le (by omega), zero_mul])
    set b := d - (a + 1)
    have hdb : a + 1 + b = d := by omega
    have hshift : q2 + r * (a + 1 + b) ≤ n + r + m := by
      by_contra hlt
      have hpow := (isDiagMatch_pow hGS d).1
      rw [← hdb] at hpow
      exact hne (by rw [← hdb, hpow (n + r + m) q2 (by omega), mul_zero])
    have hcond : (r - 1) * a + r * b ≤ m := by
      have hmul : r * (a + 1 + b) = r + (r - 1) * a + a + r * b := by
        rcases r with _ | _ | r''
        · omega
        · omega
        · simp only [Nat.add_sub_cancel]
          ring
      omega
    have ha_lt : a < m + 1 := by
      have : a ≤ (r - 1) * a := Nat.le_mul_of_pos_left a (by omega)
      omega
    have hb_lt : b < m + 1 := by
      have : b ≤ r * b := Nat.le_mul_of_pos_left b (by omega)
      omega
    refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr ha_lt, Finset.mem_range.mpr hb_lt⟩, ?_, ?_⟩
    · intro hz
      apply hne
      dsimp only at hz
      rw [if_pos hcond, PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen, if_pos hcond,
        mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen, if_pos (by omega),
        ← (isDiagMatch_pow hGS (a + 1 + b)).2 (m - ((r - 1) * a + r * b)) (n - a)] at hz
      have hidx : n - a + r * (a + 1 + b) + (m - ((r - 1) * a + r * b)) = n + r + m := by
        have hmul : r * (a + 1 + b) = r + (r - 1) * a + a + r * b := by
          rcases r with _ | _ | r''
          · omega
          · omega
          · simp only [Nat.add_sub_cancel]
            ring
        omega
      rw [hidx, show n - a = q2 by omega, hdb] at hz
      exact hz
    · dsimp only
      have hna : n - a = q2 := by omega
      exact Sigma.ext hdb (heq_of_eq (Prod.ext rfl hna))
  · intro x _ hne
    have hcond : (r - 1) * x.1 + r * x.2 ≤ m ∧ x.1 ≤ n := by
      by_contra hnot
      apply hne
      by_cases h1 : (r - 1) * x.1 + r * x.2 ≤ m
      · have h2 : ¬ x.1 ≤ n := fun h => hnot ⟨h1, h⟩
        rw [if_pos h1, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
          coeff_X_pow_mul_gen, if_neg h2, mul_zero]
      · simp [h1]
    rw [if_pos hcond.1, PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen, if_pos hcond.1,
      mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen, if_pos hcond.2,
      ← (isDiagMatch_pow hGS (x.1 + 1 + x.2)).2 (m - ((r - 1) * x.1 + r * x.2)) (n - x.1)]
    have hidx : n - x.1 + r * (x.1 + 1 + x.2) + (m - ((r - 1) * x.1 + r * x.2)) =
        n + r + m := by
      have hmul : r * (x.1 + 1 + x.2) = r + (r - 1) * x.1 + x.1 + r * x.2 := by
        rcases r with _ | _ | r''
        · omega
        · omega
        · simp only [Nat.add_sub_cancel]
          ring
      omega
    rw [hidx]
    rfl

private theorem master_diag_eq (m : ℕ) :
    PowerSeries.coeff m (diagBiv * diagSubstTrunc 2 m s2Biv) =
      PowerSeries.coeff m (diagSubstTrunc 3 m s3Biv) := by
  have hA0 : PowerSeries.coeff 0 oeisA385910Series = 0 :=
    isOeisA385910Series_oeisA385910Series.1
  let H2 : PowerSeries (PowerSeries ℤ) :=
    PowerSeries.mk fun j => PowerSeries.mk fun n =>
      Polynomial.coeff (PowerSeries.coeff (n + 2 + j)
        (oeisA385910Series.subst (x2Arg oeisA385910Series))) n
  have hmatch2 : IsDiagMatch 2 (oeisA385910Series.subst (x2Arg oeisA385910Series)) H2 :=
    ⟨hasShift_subst (by omega) hA0 isDiagMatch_diagBiv.1
        (coeff_x2Arg_lt_two hA0 (by omega)) isDiagMatch_s2.1,
      fun j n => by simp [H2]⟩
  have hprod := (isDiagMatch_mul isDiagMatch_diagBiv hmatch2).2 m
  have hrhs := diag_subst_coeff (r := 3) (by omega)
    (coeff_x3Arg_lt_three hA0 (by omega)) isDiagMatch_s3 m
  have hlhs_eq : PowerSeries.coeff m (diagBiv * H2) =
      PowerSeries.coeff m (diagBiv * diagSubstTrunc 2 m s2Biv) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hs : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    congr 1
    have hj : PowerSeries.coeff p.2 H2 =
        PowerSeries.coeff p.2 (diagSubstTrunc 2 p.2 s2Biv) := by
      simpa only [H2, PowerSeries.coeff_mk] using diag_subst_coeff (r := 2) (by omega)
        (coeff_x2Arg_lt_two hA0 (by omega)) isDiagMatch_s2 p.2
    rw [hj]
    unfold diagSubstTrunc
    rw [map_sum, map_sum]
    simp_rw [map_sum]
    rw [← Finset.sum_subset (Finset.range_mono (show p.2 + 1 ≤ m + 1 by omega))]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_subset (Finset.range_mono (show p.2 + 1 ≤ m + 1 by omega))]
      · refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h1 : (2 - 1) * a + 2 * b ≤ p.2
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, map_zero]
          split_ifs with h2
          · rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen, if_neg h1, mul_zero]
          · simp
      · intro b _ hb
        have hgt : ¬ (2 - 1) * a + 2 * b ≤ p.2 := by
          simp only [Finset.mem_range] at hb
          omega
        split_ifs with h2
        · rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen, if_neg hgt, mul_zero]
        · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      have hgt : ¬ (2 - 1) * a + 2 * b ≤ p.2 := by
        simp only [Finset.mem_range] at ha
        omega
      split_ifs with h2
      · rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen, if_neg hgt, mul_zero]
      · simp
  rw [← hlhs_eq, ← hrhs]
  refine PowerSeries.ext fun n => ?_
  rw [← hprod n, PowerSeries.coeff_mk]
  have hfeq := congr_arg (fun F => Polynomial.coeff (PowerSeries.coeff (n + 3 + m) F) n)
    isOeisA385910Series_oeisA385910Series.2.2
  rw [show n + (1 + 2) + m = n + 3 + m by omega]
  exact hfeq

/-- Paul D. Hanna's ternary-tree functional equation for the main diagonal
`D_0(t) = sum_{n >= 0} T(n + 1, n) t^n` of OEIS A385910 (OEIS A001764):
`D_0(t) = 1 + t * D_0(t)^3`. -/
theorem oeisA385910DiagSeries_zero_eq :
    oeisA385910DiagSeries 0 = 1 + PowerSeries.X * oeisA385910DiagSeries 0 ^ 3 := by
  have hm0 := master_diag_eq 0
  have ht10 : oeisA385910 1 0 = 1 := by simp [oeisA385910_col_zero]
  have hd0 : PowerSeries.coeff 0 diagBiv = oeisA385910DiagSeries 0 := by simp [diagBiv]
  have hs20 : PowerSeries.coeff 0 s2Biv =
      1 + 2 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2 := by
    have hrew : (2 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 2 =
        PowerSeries.C (2 * PowerSeries.X) * diagBiv ^ 2 := by simp [map_mul, map_ofNat]
    rw [s2Biv, hrew, map_add, PowerSeries.coeff_C_mul,
      show PowerSeries.coeff 0 (diagBiv ^ 2) = oeisA385910DiagSeries 0 ^ 2 by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hd0]]
    rw [PowerSeries.coeff_one, if_pos rfl, mul_assoc]
  have hs30 : PowerSeries.coeff 0 s3Biv =
      1 + 3 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 3 := by
    have hrew : (3 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 3 =
        PowerSeries.C (3 * PowerSeries.X) * diagBiv ^ 3 := by simp [map_mul, map_ofNat]
    rw [s3Biv, hrew, map_add, PowerSeries.coeff_C_mul,
      show PowerSeries.coeff 0 (diagBiv ^ 3) = oeisA385910DiagSeries 0 ^ 3 by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hd0]]
    rw [PowerSeries.coeff_one, if_pos rfl, mul_assoc]
  unfold diagSubstTrunc at hm0
  rw [Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_one,
    Finset.sum_range_one] at hm0
  simp only [mul_zero, add_zero, le_refl, reduceIte, ht10, map_one,
    pow_zero, mul_one, one_mul] at hm0
  rw [zero_add, pow_one, pow_one] at hm0
  have hm0' : PowerSeries.coeff 0 diagBiv * PowerSeries.coeff 0 s2Biv =
      PowerSeries.coeff 0 s3Biv := by
    rw [← hm0, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
  rw [hd0, hs20, hs30] at hm0'
  calc oeisA385910DiagSeries 0
      = oeisA385910DiagSeries 0 * (1 + 2 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) -
          2 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 3 := by ring
    _ = 1 + 3 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 3 -
          2 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 3 := by rw [hm0']
    _ = 1 + PowerSeries.X * oeisA385910DiagSeries 0 ^ 3 := by ring

private noncomputable def invOneAddX : PowerSeries ℤ :=
  PowerSeries.mk fun k => (-1 : ℤ) ^ k

private theorem one_add_X_mul_invOneAddX :
    (1 + PowerSeries.X : PowerSeries ℤ) * invOneAddX = 1 := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | m
  · simp [invOneAddX, PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, invOneAddX,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ,
      show PowerSeries.coeff (m + 1) (1 : PowerSeries ℤ) = 0 by simp]
    ring

private theorem one_add_X_cubed_mul_ternaryParam :
    (1 + PowerSeries.X : PowerSeries ℤ) ^ 3 * ternaryParamSeries = PowerSeries.X := by
  unfold ternaryParamSeries
  calc (1 + PowerSeries.X : PowerSeries ℤ) ^ 3 * (PowerSeries.X * invOneAddX ^ 3)
      = PowerSeries.X * ((1 + PowerSeries.X) * invOneAddX) ^ 3 := by ring
    _ = PowerSeries.X := by rw [one_add_X_mul_invOneAddX, one_pow, mul_one]

private theorem coeff_zero_ternaryParam : PowerSeries.coeff 0 ternaryParamSeries = 0 := by
  simp [ternaryParamSeries, PowerSeries.coeff_zero_eq_constantCoeff]

private theorem ternary_series_unique {Y F G : PowerSeries ℤ}
    (hY0 : PowerSeries.coeff 0 Y = 0) (hF : F = 1 + Y * F ^ 3) (hG : G = 1 + Y * G ^ 3) :
    F = G := by
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · have h1 := congr_arg (PowerSeries.coeff 0) hF
      have h2 := congr_arg (PowerSeries.coeff 0) hG
      have hY0' : PowerSeries.constantCoeff Y = 0 := by simpa using hY0
      simp only [map_add, map_one, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hY0',
        zero_mul, add_zero] at h1 h2
      rw [PowerSeries.coeff_zero_eq_constantCoeff, h1, h2]
    · have h1 := congr_arg (PowerSeries.coeff (m + 1)) hF
      have h2 := congr_arg (PowerSeries.coeff (m + 1)) hG
      rw [h1, h2, map_add, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hs : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp
      rcases eq_or_ne p.1 0 with hp1 | hp1
      · rw [hp1, hY0, zero_mul, zero_mul]
      · have hp2 : p.2 < m + 1 := by omega
        have hcube : ∀ k ≤ p.2, PowerSeries.coeff k (F ^ 3) = PowerSeries.coeff k (G ^ 3) := by
          intro k hk
          have hsq : ∀ j ≤ k, PowerSeries.coeff j (F ^ 2) = PowerSeries.coeff j (G ^ 2) := by
            intro j hj
            rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqs : q.1 + q.2 = j := Finset.mem_antidiagonal.mp hq
            rw [ih q.1 (by omega), ih q.2 (by omega)]
          rw [pow_succ F 2, pow_succ G 2, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqs : q.1 + q.2 = k := Finset.mem_antidiagonal.mp hq
          rw [hsq q.1 (by omega), ih q.2 (by omega)]
        rw [hcube p.2 le_rfl]

private theorem diagZero_subst_ternaryParam :
    (oeisA385910DiagSeries 0).subst ternaryParamSeries = 1 + PowerSeries.X := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  refine ternary_series_unique coeff_zero_ternaryParam ?_ ?_
  · have h := congr_arg (PowerSeries.subst ternaryParamSeries) oeisA385910DiagSeries_zero_eq
    have h1 : (1 : PowerSeries ℤ).subst ternaryParamSeries = 1 := by
      simpa using PowerSeries.subst_C (S := ℤ) (a := ternaryParamSeries) (1 : ℤ)
    rwa [PowerSeries.subst_add hs, h1, PowerSeries.subst_mul hs, PowerSeries.subst_X hs,
      PowerSeries.subst_pow hs] at h
  · rw [mul_comm, one_add_X_cubed_mul_ternaryParam]

private theorem coeff_eq_lagrange {t V : PowerSeries ℚ}
    (hV0 : PowerSeries.coeff 0 V = 1) (htV : t * V = PowerSeries.X)
    (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n F =
      PowerSeries.coeff n (F.subst t * PowerSeries.derivative ℚ t * V ^ (n + 1)) := by
  have ht0 : PowerSeries.coeff 0 t = 0 := by
    have h := congr_arg (PowerSeries.coeff 0) htV
    simpa [PowerSeries.coeff_zero_eq_constantCoeff,
      show PowerSeries.constantCoeff V = 1 by simpa using hV0] using h
  have ht1 : PowerSeries.coeff 1 t = 1 := by
    have h := congr_arg (PowerSeries.coeff 1) htV
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, ht0, zero_mul, zero_add, hV0, mul_one,
      PowerSeries.coeff_X, if_pos rfl] at h
    exact h
  have hdt0 : PowerSeries.coeff 0 (PowerSeries.derivative ℚ t) = 1 := by
    rw [PowerSeries.coeff_derivative, ht1, Nat.cast_zero, zero_add, mul_one]
  have hd_rel : PowerSeries.derivative ℚ t * V ^ 2 =
      V - PowerSeries.X * PowerSeries.derivative ℚ V := by
    have hd := congr_arg (PowerSeries.derivative ℚ) htV
    have hdX : PowerSeries.derivative ℚ (PowerSeries.X : PowerSeries ℚ) = 1 := by
      refine PowerSeries.ext fun i => ?_
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_X, PowerSeries.coeff_one]
      rcases i with _ | i' <;> simp
    rw [Derivation.leibniz, hdX] at hd
    change t * PowerSeries.derivative ℚ V + V * PowerSeries.derivative ℚ t = 1 at hd
    calc PowerSeries.derivative ℚ t * V ^ 2
        = (1 - t * PowerSeries.derivative ℚ V) * V := by
            have h' : V * PowerSeries.derivative ℚ t = 1 - t * PowerSeries.derivative ℚ V :=
              eq_sub_of_add_eq' hd
            calc PowerSeries.derivative ℚ t * V ^ 2
                = (V * PowerSeries.derivative ℚ t) * V := by ring
              _ = (1 - t * PowerSeries.derivative ℚ V) * V := by rw [h']
      _ = V - (t * V) * PowerSeries.derivative ℚ V := by ring
      _ = V - PowerSeries.X * PowerSeries.derivative ℚ V := by rw [htV]
  have hmon : ∀ k : ℕ,
      PowerSeries.coeff n (t ^ k * PowerSeries.derivative ℚ t * V ^ (n + 1)) =
        if k = n then 1 else 0 := by
    intro k
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · rw [if_neg (by omega)]
      set m := n - k
      have hm1 : 1 ≤ m := by omega
      have hmn : k + m = n := by omega
      let P : PowerSeries ℚ := PowerSeries.X ^ k * V ^ m
      have hdX : PowerSeries.derivative ℚ (PowerSeries.X : PowerSeries ℚ) = 1 := by
        refine PowerSeries.ext fun i => ?_
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_X, PowerSeries.coeff_one]
        rcases i with _ | i' <;> simp
      have hXdP : PowerSeries.X * PowerSeries.derivative ℚ P =
          PowerSeries.C (k : ℚ) * P + PowerSeries.C (m : ℚ) *
            (PowerSeries.X ^ (k + 1) * V ^ (m - 1) * PowerSeries.derivative ℚ V) := by
        have hleib : PowerSeries.derivative ℚ P =
            PowerSeries.X ^ k * PowerSeries.derivative ℚ (V ^ m) +
              V ^ m * PowerSeries.derivative ℚ (PowerSeries.X ^ k) :=
          Derivation.leibniz _ (PowerSeries.X ^ k) (V ^ m)
        rw [hleib, PowerSeries.derivative_pow V m,
          PowerSeries.derivative_pow (PowerSeries.X : PowerSeries ℚ) k, hdX, mul_one]
        have hxpow : (k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k =
            PowerSeries.X * ((k : PowerSeries ℚ) * PowerSeries.X ^ (k - 1)) := by
          rcases k with _ | k'
          · simp
          · simp only [Nat.add_sub_cancel, pow_succ']
            ring
        simp only [P, map_natCast]
        calc PowerSeries.X * (PowerSeries.X ^ k * ((m : PowerSeries ℚ) * V ^ (m - 1) *
                PowerSeries.derivative ℚ V) +
                V ^ m * ((k : PowerSeries ℚ) * PowerSeries.X ^ (k - 1)))
            = V ^ m * (PowerSeries.X * ((k : PowerSeries ℚ) * PowerSeries.X ^ (k - 1))) +
                (m : PowerSeries ℚ) * (PowerSeries.X ^ (k + 1) * V ^ (m - 1) *
                  PowerSeries.derivative ℚ V) := by rw [pow_succ']; ring
          _ = (k : PowerSeries ℚ) * (PowerSeries.X ^ k * V ^ m) +
                (m : PowerSeries ℚ) * (PowerSeries.X ^ (k + 1) * V ^ (m - 1) *
                  PowerSeries.derivative ℚ V) := by rw [← hxpow]; ring
      have hid : PowerSeries.C (m : ℚ) * (t ^ k * PowerSeries.derivative ℚ t * V ^ (n + 1)) =
          PowerSeries.C (n : ℚ) * P - PowerSeries.X * PowerSeries.derivative ℚ P := by
        have hvsplit : V ^ (n + 1) = V ^ k * V ^ (m - 1) * V ^ 2 := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have hvm : V ^ (m - 1) * V = V ^ m := by
          rw [← pow_succ]
          congr 1
          omega
        have htk : t ^ k * V ^ k = PowerSeries.X ^ k := by rw [← mul_pow, htV]
        have hrew : t ^ k * PowerSeries.derivative ℚ t * V ^ (n + 1) =
            P - PowerSeries.X ^ (k + 1) * V ^ (m - 1) * PowerSeries.derivative ℚ V := by
          calc t ^ k * PowerSeries.derivative ℚ t * V ^ (n + 1)
              = (t ^ k * V ^ k) * V ^ (m - 1) * (PowerSeries.derivative ℚ t * V ^ 2) := by
                  rw [hvsplit]; ring
            _ = PowerSeries.X ^ k * V ^ (m - 1) *
                  (V - PowerSeries.X * PowerSeries.derivative ℚ V) := by rw [htk, hd_rel]
            _ = PowerSeries.X ^ k * (V ^ (m - 1) * V) -
                  PowerSeries.X ^ (k + 1) * V ^ (m - 1) * PowerSeries.derivative ℚ V := by
                  rw [pow_succ']; ring
            _ = P - PowerSeries.X ^ (k + 1) * V ^ (m - 1) * PowerSeries.derivative ℚ V := by
                  rw [hvm]
        have hnkm : PowerSeries.C (n : ℚ) =
            PowerSeries.C (k : ℚ) + PowerSeries.C (m : ℚ) := by
          rw [← hmn, Nat.cast_add, map_add]
        rw [hrew, hXdP, hnkm]
        ring
      have hc := congr_arg (PowerSeries.coeff n) hid
      have hn1 : 1 ≤ n := by omega
      rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul] at hc
      have hxc : PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ℚ P) =
          (n : ℚ) * PowerSeries.coeff n P := by
        rcases n with _ | n'
        · omega
        · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
          push_cast
          ring
      rw [hxc, sub_self] at hc
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hc).resolve_left hm_ne
    · rw [if_pos rfl]
      have hrew : t ^ k * PowerSeries.derivative ℚ t * V ^ (k + 1) =
          PowerSeries.X ^ k * (PowerSeries.derivative ℚ t * V) := by
        calc t ^ k * PowerSeries.derivative ℚ t * V ^ (k + 1)
            = (t * V) ^ k * (PowerSeries.derivative ℚ t * V) := by rw [pow_succ, mul_pow]; ring
          _ = PowerSeries.X ^ k * (PowerSeries.derivative ℚ t * V) := by rw [htV]
      rw [hrew, coeff_X_pow_mul_gen, if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hdt0, hV0, mul_one]
    · rw [if_neg (by omega), mul_assoc, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hs : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      have htz : ∀ i < 1, PowerSeries.coeff i t = 0 := fun i hi => by
        have hi0 : i = 0 := by omega
        simpa [hi0] using ht0
      rw [coeff_pow_eq_zero_of_lt htz k p.1 (by omega), zero_mul]
  let G : PowerSeries ℚ :=
    ∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k F) * t ^ k
  have hdiff : ∀ j ≤ n, PowerSeries.coeff j (F.subst t) = PowerSeries.coeff j G := by
    intro j hj
    rw [coeff_subst_eq_sum ht0 F j (n + 1) (by omega)]
    simp only [G, map_sum, PowerSeries.coeff_C_mul]
  have hprod_eq : PowerSeries.coeff n (F.subst t * PowerSeries.derivative ℚ t * V ^ (n + 1)) =
      PowerSeries.coeff n (G * PowerSeries.derivative ℚ t * V ^ (n + 1)) := by
    rw [mul_assoc, mul_assoc, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hs : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rw [hdiff p.1 (by omega)]
  rw [hprod_eq]
  simp only [G, Finset.sum_mul, mul_assoc, map_sum, PowerSeries.coeff_C_mul]
  have hsimp : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k F *
        PowerSeries.coeff n (t ^ k * (PowerSeries.derivative ℚ t * V ^ (n + 1))) =
        if k = n then PowerSeries.coeff n F else 0 := by
    intro k _
    rw [← mul_assoc, hmon k]
    split_ifs with hkn
    · rw [hkn, mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr (by omega))]

private noncomputable def tParamQ : PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ) ternaryParamSeries

private noncomputable def vParamQ : PowerSeries ℚ :=
  (1 + PowerSeries.X) ^ 3

private theorem tParamQ_mul_vParamQ : tParamQ * vParamQ = PowerSeries.X := by
  have h := congr_arg (PowerSeries.map (Int.castRingHom ℚ)) one_add_X_cubed_mul_ternaryParam
  simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X] at h
  rw [mul_comm] at h
  exact h

private theorem deriv_tParamQ_mul_vParamQ_sq :
    PowerSeries.derivative ℚ tParamQ * vParamQ ^ 2 =
      (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ 2 := by
  have hd := congr_arg (PowerSeries.derivative ℚ) tParamQ_mul_vParamQ
  have hdX : PowerSeries.derivative ℚ (PowerSeries.X : PowerSeries ℚ) = 1 := by
    refine PowerSeries.ext fun i => ?_
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_X, PowerSeries.coeff_one]
    rcases i with _ | i' <;> simp
  have hd1X : PowerSeries.derivative ℚ (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by
    rw [map_add, PowerSeries.derivative_one, hdX, zero_add]
  have hdV : PowerSeries.derivative ℚ vParamQ = 3 * (1 + PowerSeries.X) ^ 2 := by
    unfold vParamQ
    rw [PowerSeries.derivative_pow, hd1X, mul_one]
    norm_num
  rw [Derivation.leibniz, hdX, hdV] at hd
  change tParamQ * (3 * (1 + PowerSeries.X) ^ 2) + vParamQ * PowerSeries.derivative ℚ tParamQ = 1
    at hd
  have h' : vParamQ * PowerSeries.derivative ℚ tParamQ =
      1 - tParamQ * (3 * (1 + PowerSeries.X) ^ 2) := eq_sub_of_add_eq' hd
  calc PowerSeries.derivative ℚ tParamQ * vParamQ ^ 2
      = (vParamQ * PowerSeries.derivative ℚ tParamQ) * vParamQ := by ring
    _ = (1 - tParamQ * (3 * (1 + PowerSeries.X) ^ 2)) * vParamQ := by rw [h']
    _ = vParamQ - 3 * (tParamQ * vParamQ) * (1 + PowerSeries.X) ^ 2 := by ring
    _ = (1 + PowerSeries.X) ^ 3 - 3 * PowerSeries.X * (1 + PowerSeries.X) ^ 2 := by
          rw [tParamQ_mul_vParamQ]; rfl
    _ = (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ 2 := by ring

private theorem coeff_one_add_X_pow_Q (M k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℚ) ^ M) = (Nat.choose M k : ℚ) := by
  have hcoe : (1 + PowerSeries.X : PowerSeries ℚ) ^ M =
      (((1 + Polynomial.X : Polynomial ℚ) ^ M : Polynomial ℚ) : PowerSeries ℚ) := by
    simp
  rw [hcoe, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Exact binomial closed form for the main diagonal of OEIS A385910 (OEIS A001764):
`(2n + 1) * T(n + 1, n) = choose(3n, n)` for every `n >= 0`. -/
theorem oeisA385910_main_diag (n : ℕ) :
    (2 * n + 1 : ℤ) * oeisA385910 (n + 1) n = (Nat.choose (3 * n) n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [oeisA385910_col_zero]
  · have hn1 : 1 ≤ n := by omega
    let D0Q : PowerSeries ℚ :=
      PowerSeries.map (Int.castRingHom ℚ) (oeisA385910DiagSeries 0)
    have hsub : D0Q.subst tParamQ = 1 + PowerSeries.X := by
      have h := congr_arg (PowerSeries.map (Int.castRingHom ℚ)) diagZero_subst_ternaryParam
      have hms : PowerSeries.map (Int.castRingHom ℚ)
          ((oeisA385910DiagSeries 0).subst ternaryParamSeries) = D0Q.subst tParamQ :=
        PowerSeries.map_subst (h := Int.castRingHom ℚ)
          (hasSubst_of_coeff_zero coeff_zero_ternaryParam) (oeisA385910DiagSeries 0)
      rw [hms] at h
      simpa using h
    have hV0 : PowerSeries.coeff 0 vParamQ = 1 := by
      simp [vParamQ, PowerSeries.coeff_zero_eq_constantCoeff]
    have hlag := coeff_eq_lagrange hV0 tParamQ_mul_vParamQ D0Q n
    have hprod : D0Q.subst tParamQ * PowerSeries.derivative ℚ tParamQ * vParamQ ^ (n + 1) =
        (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ (3 * n) := by
      have hv : vParamQ ^ (n + 1) = vParamQ ^ 2 * (1 + PowerSeries.X) ^ (3 * (n - 1)) := by
        unfold vParamQ
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        omega
      calc D0Q.subst tParamQ * PowerSeries.derivative ℚ tParamQ * vParamQ ^ (n + 1)
          = (1 + PowerSeries.X) * (PowerSeries.derivative ℚ tParamQ * vParamQ ^ 2) *
              (1 + PowerSeries.X) ^ (3 * (n - 1)) := by rw [hsub, hv]; ring
        _ = (1 - 2 * PowerSeries.X) *
              ((1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ (3 * (n - 1))) := by
              rw [deriv_tParamQ_mul_vParamQ_sq]; ring
        _ = (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ (3 * n) := by
              rw [← pow_add]; congr 2; omega
    rw [hprod] at hlag
    have hc : PowerSeries.coeff n
        ((1 - 2 * PowerSeries.X) * (1 + PowerSeries.X : PowerSeries ℚ) ^ (3 * n)) =
        (Nat.choose (3 * n) n : ℚ) - 2 * (Nat.choose (3 * n) (n - 1) : ℚ) := by
      have hrew : (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X : PowerSeries ℚ) ^ (3 * n) =
          (1 + PowerSeries.X) ^ (3 * n) -
            PowerSeries.C 2 * (PowerSeries.X * (1 + PowerSeries.X) ^ (3 * n)) := by
        simp only [map_ofNat]; ring
      rw [hrew, map_sub, PowerSeries.coeff_C_mul, coeff_one_add_X_pow_Q]
      rcases n with _ | m
      · omega
      · rw [PowerSeries.coeff_succ_X_mul, coeff_one_add_X_pow_Q, Nat.add_sub_cancel]
    rw [hc] at hlag
    have hD0c : PowerSeries.coeff n D0Q = (oeisA385910 (n + 1) n : ℚ) := by
      simp [D0Q, oeisA385910DiagSeries]
    rw [hD0c] at hlag
    have habs : n * Nat.choose (3 * n) n = (2 * n + 1) * Nat.choose (3 * n) (n - 1) := by
      have h2 := Nat.choose_succ_right_eq (3 * n) (n - 1)
      rw [show n - 1 + 1 = n by omega, show 3 * n - (n - 1) = 2 * n + 1 by omega] at h2
      linarith
    have habsQ : (n : ℚ) * (Nat.choose (3 * n) n : ℚ) =
        (2 * (n : ℚ) + 1) * (Nat.choose (3 * n) (n - 1) : ℚ) := by exact_mod_cast habs
    have hq : (2 * (n : ℚ) + 1) * (oeisA385910 (n + 1) n : ℚ) = (Nat.choose (3 * n) n : ℚ) := by
      rw [hlag]
      linarith
    exact_mod_cast hq

/-- Exact algebraic equation for the signed first subdiagonal generating series
`D_1(t) = sum_{n >= 0} T(n + 2, n) t^n` of OEIS A385910 in terms of the main diagonal `D_0(t)`:
`(1 - 3 t D_0(t)^2) * D_1(t) = -t * D_0(t) * (1 + 2 t D_0(t)^2)^2`. -/
theorem oeisA385910DiagSeries_one_eq :
    (1 - 3 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) * oeisA385910DiagSeries 1 =
      -(PowerSeries.X * oeisA385910DiagSeries 0 *
        (1 + 2 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) ^ 2) := by
  set D0 := oeisA385910DiagSeries 0
  set D1 := oeisA385910DiagSeries 1
  have ht10 : oeisA385910 1 0 = 1 := by simp [oeisA385910_col_zero]
  have ht21 : oeisA385910 2 1 = 1 := by
    have h := oeisA385910_main_diag 1
    norm_num at h
    omega
  have hd0 : PowerSeries.coeff 0 diagBiv = D0 := by simp [diagBiv, D0]
  have hd1 : PowerSeries.coeff 1 diagBiv = D1 := by simp [diagBiv, D1]
  have hB2_0 : PowerSeries.coeff 0 (diagBiv ^ 2) = D0 ^ 2 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hd0]
  have hB2_1 : PowerSeries.coeff 1 (diagBiv ^ 2) = 2 * D0 * D1 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1]
    ring
  have hB3_1 : PowerSeries.coeff 1 (diagBiv ^ 3) = 3 * D0 ^ 2 * D1 := by
    rw [pow_succ diagBiv 2, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, hB2_0, hB2_1, hd0, hd1]
    ring
  have hs2_0 : PowerSeries.coeff 0 s2Biv = 1 + 2 * PowerSeries.X * D0 ^ 2 := by
    have hrew : (2 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 2 =
        PowerSeries.C (2 * PowerSeries.X) * diagBiv ^ 2 := by simp [map_mul, map_ofNat]
    rw [s2Biv, hrew, map_add, PowerSeries.coeff_C_mul, hB2_0]
    simp [mul_assoc]
  have hs2_1 : PowerSeries.coeff 1 s2Biv = 4 * PowerSeries.X * D0 * D1 := by
    have hrew : (2 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 2 =
        PowerSeries.C (2 * PowerSeries.X) * diagBiv ^ 2 := by simp [map_mul, map_ofNat]
    rw [s2Biv, hrew, map_add, show PowerSeries.coeff 1 (1 : PowerSeries (PowerSeries ℤ)) = 0
      by simp, zero_add, PowerSeries.coeff_C_mul, hB2_1]
    ring
  have hs3_1 : PowerSeries.coeff 1 s3Biv = 9 * PowerSeries.X * D0 ^ 2 * D1 := by
    have hrew : (3 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 3 =
        PowerSeries.C (3 * PowerSeries.X) * diagBiv ^ 3 := by simp [map_mul, map_ofNat]
    rw [s3Biv, hrew, map_add, show PowerSeries.coeff 1 (1 : PowerSeries (PowerSeries ℤ)) = 0
      by simp, zero_add, PowerSeries.coeff_C_mul, hB3_1]
    ring
  have hm1 := master_diag_eq 1
  unfold diagSubstTrunc at hm1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hm1
  rw [ht10, ht21] at hm1
  norm_num at hm1
  simp only [mul_add, map_add] at hm1
  have hl1 : PowerSeries.coeff 1 (diagBiv * s2Biv) =
      D0 * (4 * PowerSeries.X * D0 * D1) + D1 * (1 + 2 * PowerSeries.X * D0 ^ 2) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1, hs2_0, hs2_1]
  have hl2 : PowerSeries.coeff 1 (diagBiv * (PowerSeries.C PowerSeries.X *
      (PowerSeries.X * s2Biv ^ 2))) =
      PowerSeries.X * D0 * (1 + 2 * PowerSeries.X * D0 ^ 2) ^ 2 := by
    have hrew : diagBiv * (PowerSeries.C PowerSeries.X * (PowerSeries.X * s2Biv ^ 2)) =
        PowerSeries.X * (PowerSeries.C PowerSeries.X * (diagBiv * s2Biv ^ 2)) := by ring
    rw [hrew, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hd0, hs2_0]
    ring
  rw [hl1, hl2, hs3_1] at hm1
  calc (1 - 3 * PowerSeries.X * D0 ^ 2) * D1
      = (D0 * (4 * PowerSeries.X * D0 * D1) + D1 * (1 + 2 * PowerSeries.X * D0 ^ 2) +
          PowerSeries.X * D0 * (1 + 2 * PowerSeries.X * D0 ^ 2) ^ 2) -
          9 * PowerSeries.X * D0 ^ 2 * D1 -
          PowerSeries.X * D0 * (1 + 2 * PowerSeries.X * D0 ^ 2) ^ 2 := by ring
    _ = -(PowerSeries.X * D0 * (1 + 2 * PowerSeries.X * D0 ^ 2) ^ 2) := by rw [hm1]; ring

private theorem nzdiv_one_sub_two_X {f g : PowerSeries ℤ}
    (h : (1 - 2 * PowerSeries.X) * f = (1 - 2 * PowerSeries.X) * g) : f = g := by
  have hinv : (1 - 2 * PowerSeries.X : PowerSeries ℤ) *
      PowerSeries.mk (fun k => (2 : ℤ) ^ k) = 1 := by
    refine PowerSeries.ext fun n => ?_
    rcases n with _ | m
    · simp [PowerSeries.coeff_zero_eq_constantCoeff]
    · have hrew : (1 - 2 * PowerSeries.X : PowerSeries ℤ) *
          PowerSeries.mk (fun k => (2 : ℤ) ^ k) =
          PowerSeries.mk (fun k => (2 : ℤ) ^ k) -
            PowerSeries.C 2 * (PowerSeries.X * PowerSeries.mk (fun k => (2 : ℤ) ^ k)) := by
        simp only [map_ofNat]; ring
      rw [hrew, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ,
        show PowerSeries.coeff (m + 1) (1 : PowerSeries ℤ) = 0 by simp]
      ring
  calc f = ((1 - 2 * PowerSeries.X) * PowerSeries.mk (fun k => (2 : ℤ) ^ k)) * f := by
          rw [hinv, one_mul]
    _ = PowerSeries.mk (fun k => (2 : ℤ) ^ k) * ((1 - 2 * PowerSeries.X) * f) := by ring
    _ = PowerSeries.mk (fun k => (2 : ℤ) ^ k) * ((1 - 2 * PowerSeries.X) * g) := by rw [h]
    _ = ((1 - 2 * PowerSeries.X) * PowerSeries.mk (fun k => (2 : ℤ) ^ k)) * g := by ring
    _ = g := by rw [hinv, one_mul]

private theorem nzdiv_one_add_X {f g : PowerSeries ℤ}
    (h : (1 + PowerSeries.X) * f = (1 + PowerSeries.X) * g) : f = g := by
  calc f = ((1 + PowerSeries.X) * invOneAddX) * f := by rw [one_add_X_mul_invOneAddX, one_mul]
    _ = invOneAddX * ((1 + PowerSeries.X) * f) := by ring
    _ = invOneAddX * ((1 + PowerSeries.X) * g) := by rw [h]
    _ = ((1 + PowerSeries.X) * invOneAddX) * g := by ring
    _ = g := by rw [one_add_X_mul_invOneAddX, one_mul]

private theorem diagOne_subst_ternaryParam :
    (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ 3 *
        (oeisA385910DiagSeries 1).subst ternaryParamSeries =
      -(PowerSeries.X * (1 + 3 * PowerSeries.X) ^ 2) := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  have h1 : (1 : PowerSeries ℤ).subst ternaryParamSeries = 1 := by
    simpa using PowerSeries.subst_C (S := ℤ) (a := ternaryParamSeries) (1 : ℤ)
  have hc : ∀ k : ℤ, (PowerSeries.C k : PowerSeries ℤ).subst ternaryParamSeries =
      PowerSeries.C k := fun k => by
    simpa using PowerSeries.subst_C (S := ℤ) (a := ternaryParamSeries) k
  have htG2 : (1 + PowerSeries.X : PowerSeries ℤ) *
      (ternaryParamSeries * (1 + PowerSeries.X) ^ 2) = PowerSeries.X := by
    calc (1 + PowerSeries.X : PowerSeries ℤ) * (ternaryParamSeries * (1 + PowerSeries.X) ^ 2)
        = (1 + PowerSeries.X) ^ 3 * ternaryParamSeries := by ring
      _ = PowerSeries.X := one_add_X_cubed_mul_ternaryParam
  have hsub := congr_arg (PowerSeries.subst ternaryParamSeries) oeisA385910DiagSeries_one_eq
  have h2rew : (2 : PowerSeries ℤ) = PowerSeries.C 2 := by simp
  have h3rew : (3 : PowerSeries ℤ) = PowerSeries.C 3 := by simp
  have hneg : ∀ F : PowerSeries ℤ, (-F).subst ternaryParamSeries = -(F.subst ternaryParamSeries) :=
    fun F => by
      have h0 : (0 : PowerSeries ℤ).subst ternaryParamSeries = 0 := by simpa using hc 0
      simpa [h0] using PowerSeries.subst_sub hs 0 F
  rw [h2rew, h3rew, PowerSeries.subst_mul hs, PowerSeries.subst_sub hs, h1,
    PowerSeries.subst_mul hs, PowerSeries.subst_mul hs, hc 3, PowerSeries.subst_X hs,
    PowerSeries.subst_pow hs, diagZero_subst_ternaryParam, hneg, PowerSeries.subst_mul hs,
    PowerSeries.subst_mul hs, PowerSeries.subst_X hs, diagZero_subst_ternaryParam,
    PowerSeries.subst_pow hs, PowerSeries.subst_add hs, h1, PowerSeries.subst_mul hs,
    PowerSeries.subst_mul hs, hc 2, PowerSeries.subst_X hs, PowerSeries.subst_pow hs,
    diagZero_subst_ternaryParam] at hsub
  simp only [map_ofNat] at hsub
  set t := ternaryParamSeries
  set U := (1 + PowerSeries.X : PowerSeries ℤ)
  set D1u := (oeisA385910DiagSeries 1).subst t
  have hfactor1 : U * (1 - 3 * t * U ^ 2) = 1 - 2 * PowerSeries.X := by
    calc U * (1 - 3 * t * U ^ 2) = U - 3 * (U * (t * U ^ 2)) := by ring
      _ = (1 + PowerSeries.X) - 3 * PowerSeries.X := by rw [htG2]
      _ = 1 - 2 * PowerSeries.X := by ring
  have hfactor2 : U * (1 + 2 * t * U ^ 2) = 1 + 3 * PowerSeries.X := by
    calc U * (1 + 2 * t * U ^ 2) = U + 2 * (U * (t * U ^ 2)) := by ring
      _ = (1 + PowerSeries.X) + 2 * PowerSeries.X := by rw [htG2]
      _ = 1 + 3 * PowerSeries.X := by ring
  have hmul := congr_arg (fun F => U ^ 4 * F) hsub
  have hl : U ^ 4 * ((1 - 3 * t * U ^ 2) * D1u) = (1 - 2 * PowerSeries.X) * U ^ 3 * D1u := by
    calc U ^ 4 * ((1 - 3 * t * U ^ 2) * D1u) = (U * (1 - 3 * t * U ^ 2)) * U ^ 3 * D1u := by ring
      _ = (1 - 2 * PowerSeries.X) * U ^ 3 * D1u := by rw [hfactor1]
  have hr : U ^ 4 * -(t * U * (1 + 2 * t * U ^ 2) ^ 2) =
      -(PowerSeries.X * (1 + 3 * PowerSeries.X) ^ 2) := by
    calc U ^ 4 * -(t * U * (1 + 2 * t * U ^ 2) ^ 2)
        = -((U ^ 3 * t) * (U * (1 + 2 * t * U ^ 2)) ^ 2) := by ring
      _ = -(PowerSeries.X * (1 + 3 * PowerSeries.X) ^ 2) := by
          rw [one_add_X_cubed_mul_ternaryParam, hfactor2]
  rwa [hl, hr] at hmul

private theorem binomial_four_forms (n : ℕ) (hn : 2 ≤ n) :
    let s := Nat.choose (3 * n - 4) (n - 1) + 6 * Nat.choose (3 * n - 4) (n - 2) +
      9 * (if 3 ≤ n then Nat.choose (3 * n - 4) (n - 3) else 0)
    3 * (3 * n - 2) * s = (25 * n - 26) * Nat.choose (3 * n - 2) (n - 1) ∧
      (6 * n - 3) * s = (25 * n - 26) * Nat.choose (3 * n - 3) (n - 1) ∧
      s = Nat.choose (3 * n - 2) (n - 1) + 4 * Nat.choose (3 * n - 3) (n - 2) +
        4 * (if 3 ≤ n then Nat.choose (3 * n - 4) (n - 3) else 0) := by
  intro s
  rcases eq_or_lt_of_le hn with rfl | hn3
  · norm_num [s]
  · set m := n - 3
    have hn_eq : n = m + 3 := by omega
    have h3n4 : 3 * n - 4 = 3 * m + 5 := by omega
    have h3n3 : 3 * n - 3 = 3 * m + 6 := by omega
    have h3n2 : 3 * n - 2 = 3 * m + 7 := by omega
    have hn1 : n - 1 = m + 2 := by omega
    have hn2 : n - 2 = m + 1 := by omega
    have hn3' : n - 3 = m := by omega
    set c0 := Nat.choose (3 * m + 5) m
    set c1 := Nat.choose (3 * m + 5) (m + 1)
    set c2 := Nat.choose (3 * m + 5) (m + 2)
    set d1 := Nat.choose (3 * m + 6) (m + 1)
    set d2 := Nat.choose (3 * m + 6) (m + 2)
    set e2 := Nat.choose (3 * m + 7) (m + 2)
    have hp1 : d1 = c0 + c1 := Nat.choose_succ_succ (3 * m + 5) m
    have hp2 : d2 = c1 + c2 := Nat.choose_succ_succ (3 * m + 5) (m + 1)
    have hp3 : e2 = d1 + d2 := Nat.choose_succ_succ (3 * m + 6) (m + 1)
    have hs_eq : s = c2 + 6 * c1 + 9 * c0 := by
      simp only [s, show 3 ≤ n by omega, reduceIte, h3n4, hn1, hn2, hn3', c0, c1, c2]
    have hform4 : s = e2 + 4 * d1 + 4 * c0 := by linarith
    have hr1 : c1 * (m + 1) = c0 * (2 * m + 5) := by
      have h := (Nat.choose_succ_right_eq (3 * m + 5) m).symm
      rw [show 3 * m + 5 - m = 2 * m + 5 by omega] at h
      exact h.symm
    have hr2 : c2 * (m + 2) = c1 * (2 * m + 4) := by
      have h := (Nat.choose_succ_right_eq (3 * m + 5) (m + 1)).symm
      rw [show 3 * m + 5 - (m + 1) = 2 * m + 4 by omega] at h
      exact h.symm
    have hr1z : (c1 : ℤ) * (m + 1) = (c0 : ℤ) * (2 * m + 5) := by exact_mod_cast hr1
    have hr2z : (c2 : ℤ) * (m + 2) = (c1 : ℤ) * (2 * m + 4) := by exact_mod_cast hr2
    have h1z : (3 : ℤ) * (3 * m + 7) * ((c2 : ℤ) + 6 * c1 + 9 * c0) * ((m + 1) * (m + 2)) =
        (25 * m + 49) * ((c0 : ℤ) + 2 * c1 + c2) * ((m + 1) * (m + 2)) := by
      have hc2 : (c2 : ℤ) * ((m + 1) * (m + 2)) = (c0 : ℤ) * ((2 * m + 5) * (2 * m + 4)) := by
        calc (c2 : ℤ) * ((m + 1) * (m + 2)) = (c2 * (m + 2)) * (m + 1) := by ring
          _ = (c1 * (m + 1)) * (2 * m + 4) := by rw [hr2z]; ring
          _ = (c0 : ℤ) * ((2 * m + 5) * (2 * m + 4)) := by rw [hr1z]; ring
      have hc1 : (c1 : ℤ) * ((m + 1) * (m + 2)) = (c0 : ℤ) * ((2 * m + 5) * (m + 2)) := by
        calc (c1 : ℤ) * ((m + 1) * (m + 2)) = (c1 * (m + 1)) * (m + 2) := by ring
          _ = (c0 : ℤ) * ((2 * m + 5) * (m + 2)) := by rw [hr1z]; ring
      calc (3 : ℤ) * (3 * m + 7) * ((c2 : ℤ) + 6 * c1 + 9 * c0) * ((m + 1) * (m + 2))
          = 3 * (3 * m + 7) * (c2 * ((m + 1) * (m + 2)) + 6 * (c1 * ((m + 1) * (m + 2))) +
              9 * c0 * ((m + 1) * (m + 2))) := by ring
        _ = (25 * m + 49) * (c0 * ((m + 1) * (m + 2)) + 2 * (c1 * ((m + 1) * (m + 2))) +
              c2 * ((m + 1) * (m + 2))) := by rw [hc2, hc1]; ring
        _ = (25 * m + 49) * ((c0 : ℤ) + 2 * c1 + c2) * ((m + 1) * (m + 2)) := by ring
    have h2z : (6 * (m : ℤ) + 15) * ((c2 : ℤ) + 6 * c1 + 9 * c0) * ((m + 1) * (m + 2)) =
        (25 * m + 49) * ((c1 : ℤ) + c2) * ((m + 1) * (m + 2)) := by
      have hc2 : (c2 : ℤ) * ((m + 1) * (m + 2)) = (c0 : ℤ) * ((2 * m + 5) * (2 * m + 4)) := by
        calc (c2 : ℤ) * ((m + 1) * (m + 2)) = (c2 * (m + 2)) * (m + 1) := by ring
          _ = (c1 * (m + 1)) * (2 * m + 4) := by rw [hr2z]; ring
          _ = (c0 : ℤ) * ((2 * m + 5) * (2 * m + 4)) := by rw [hr1z]; ring
      have hc1 : (c1 : ℤ) * ((m + 1) * (m + 2)) = (c0 : ℤ) * ((2 * m + 5) * (m + 2)) := by
        calc (c1 : ℤ) * ((m + 1) * (m + 2)) = (c1 * (m + 1)) * (m + 2) := by ring
          _ = (c0 : ℤ) * ((2 * m + 5) * (m + 2)) := by rw [hr1z]; ring
      calc (6 * (m : ℤ) + 15) * ((c2 : ℤ) + 6 * c1 + 9 * c0) * ((m + 1) * (m + 2))
          = (6 * m + 15) * (c2 * ((m + 1) * (m + 2)) + 6 * (c1 * ((m + 1) * (m + 2))) +
              9 * c0 * ((m + 1) * (m + 2))) := by ring
        _ = (25 * m + 49) * (c1 * ((m + 1) * (m + 2)) + c2 * ((m + 1) * (m + 2))) := by
              rw [hc2, hc1]; ring
        _ = (25 * m + 49) * ((c1 : ℤ) + c2) * ((m + 1) * (m + 2)) := by ring
    have hnz : ((m : ℤ) + 1) * ((m : ℤ) + 2) ≠ 0 := mul_ne_zero (by omega) (by omega)
    have h1z' := mul_right_cancel₀ hnz h1z
    have h2z' := mul_right_cancel₀ hnz h2z
    have he2z : (e2 : ℤ) = (c0 : ℤ) + 2 * c1 + c2 := by exact_mod_cast (show e2 = c0 + 2 * c1 + c2
      by omega)
    have hd2z : (d2 : ℤ) = (c1 : ℤ) + c2 := by exact_mod_cast hp2
    rw [← he2z] at h1z'
    rw [← hd2z] at h2z'
    have h1n : 3 * (3 * m + 7) * s = (25 * m + 49) * e2 := by
      rw [hs_eq]
      exact_mod_cast h1z'
    have h2n : (6 * m + 15) * s = (25 * m + 49) * d2 := by
      rw [hs_eq]
      exact_mod_cast h2z'
    refine ⟨?_, ?_, ?_⟩
    · simpa [h3n2, hn1, show 25 * n - 26 = 25 * m + 49 by omega, e2] using h1n
    · simpa [h3n3, hn1, show 6 * n - 3 = 6 * m + 15 by omega,
        show 25 * n - 26 = 25 * m + 49 by omega, d2] using h2n
    · simpa [h3n2, h3n3, h3n4, hn1, hn2, hn3', show 3 ≤ n by omega, e2, d1, c0] using hform4

/-- Four equivalent exact binomial closed forms for OEIS A385912 for every `n >= 2` (complementing
`a(1) = 1`): the single-binomial form `3 * (3n - 2) * a(n) = (25n - 26) * choose(3n - 2, n - 1)`,
the reduced single-binomial identity `(6n - 3) * a(n) = (25n - 26) * choose(3n - 3, n - 1)`, the
Lagrange sum `choose(3n - 4, n - 1) + 6 * choose(3n - 4, n - 2) + 9 * choose(3n - 4, n - 3)`,
and the mod-`4` transparent decomposition
`choose(3n - 2, n - 1) + 4 * choose(3n - 3, n - 2) + 4 * choose(3n - 4, n - 3)`. -/
theorem oeisA385912_closed_forms (n : ℕ) (hn : 2 ≤ n) :
    3 * (3 * n - 2) * oeisA385912 n = (25 * n - 26) * Nat.choose (3 * n - 2) (n - 1) ∧
      (6 * n - 3) * oeisA385912 n = (25 * n - 26) * Nat.choose (3 * n - 3) (n - 1) ∧
      oeisA385912 n = Nat.choose (3 * n - 4) (n - 1) + 6 * Nat.choose (3 * n - 4) (n - 2) +
        9 * (if 3 ≤ n then Nat.choose (3 * n - 4) (n - 3) else 0) ∧
      oeisA385912 n = Nat.choose (3 * n - 2) (n - 1) + 4 * Nat.choose (3 * n - 3) (n - 2) +
        4 * (if 3 ≤ n then Nat.choose (3 * n - 4) (n - 3) else 0) := by
  obtain ⟨hf1, hf2, hf4⟩ := binomial_four_forms n hn
  set s := Nat.choose (3 * n - 4) (n - 1) + 6 * Nat.choose (3 * n - 4) (n - 2) +
    9 * (if 3 ≤ n then Nat.choose (3 * n - 4) (n - 3) else 0)
  have han : oeisA385912 n = s := by
    unfold oeisA385912
    rw [if_neg (by omega), if_neg (by omega), ← hf1,
      Nat.mul_div_cancel_left s (by omega)]
  exact ⟨by rwa [han], by rwa [han], han, han.trans hf4⟩

/-- Exact identification of the unsigned first subdiagonal of OEIS A385910 with `oeisA385912`:
for every `n >= 1`, `-T(n + 2, n) = a(n)`. -/
theorem oeisA385912_eq_neg_subdiag (n : ℕ) (hn : 1 ≤ n) :
    -oeisA385910 (n + 2) n = (oeisA385912 n : ℤ) := by
  let negD1Q : PowerSeries ℚ :=
    PowerSeries.map (Int.castRingHom ℚ) (-oeisA385910DiagSeries 1)
  have hV0 : PowerSeries.coeff 0 vParamQ = 1 := by
    simp [vParamQ, PowerSeries.coeff_zero_eq_constantCoeff]
  have hlag := coeff_eq_lagrange hV0 tParamQ_mul_vParamQ negD1Q n
  have hparamQ : (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ 3 * negD1Q.subst tParamQ =
      PowerSeries.X * (1 + 3 * PowerSeries.X : PowerSeries ℚ) ^ 2 := by
    have h := congr_arg (fun F => PowerSeries.map (Int.castRingHom ℚ) (-F))
      diagOne_subst_ternaryParam
    have hneg : (-oeisA385910DiagSeries 1).subst ternaryParamSeries =
        -((oeisA385910DiagSeries 1).subst ternaryParamSeries) := by
      have h0 : (0 : PowerSeries ℤ).subst ternaryParamSeries = 0 := by
        simpa using PowerSeries.subst_C (S := ℤ) (a := ternaryParamSeries) (0 : ℤ)
      simpa [h0] using PowerSeries.subst_sub
        (hasSubst_of_coeff_zero coeff_zero_ternaryParam) 0 (oeisA385910DiagSeries 1)
    have hrew : -((1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ 3 *
        (oeisA385910DiagSeries 1).subst ternaryParamSeries) =
        (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ 3 *
          (-oeisA385910DiagSeries 1).subst ternaryParamSeries := by rw [hneg]; ring
    rw [hrew, neg_neg] at h
    simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, PowerSeries.map_X] at h
    have hms : PowerSeries.map (Int.castRingHom ℚ)
        ((-oeisA385910DiagSeries 1).subst ternaryParamSeries) = negD1Q.subst tParamQ :=
      PowerSeries.map_subst (h := Int.castRingHom ℚ)
        (hasSubst_of_coeff_zero coeff_zero_ternaryParam) (-oeisA385910DiagSeries 1)
    rwa [hms] at h
  have hcancel : ∀ {f g : PowerSeries ℚ},
      (1 - 2 * PowerSeries.X) * f = (1 - 2 * PowerSeries.X) * g → f = g := by
    intro f g h
    have hinv : (1 - 2 * PowerSeries.X : PowerSeries ℚ) *
        PowerSeries.mk (fun k => (2 : ℚ) ^ k) = 1 := by
      refine PowerSeries.ext fun i => ?_
      rcases i with _ | m
      · simp [PowerSeries.coeff_zero_eq_constantCoeff]
      · have hr : (1 - 2 * PowerSeries.X : PowerSeries ℚ) *
            PowerSeries.mk (fun k => (2 : ℚ) ^ k) =
            PowerSeries.mk (fun k => (2 : ℚ) ^ k) -
              PowerSeries.C 2 * (PowerSeries.X * PowerSeries.mk (fun k => (2 : ℚ) ^ k)) := by
          simp only [map_ofNat]; ring
        rw [hr, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ,
          show PowerSeries.coeff (m + 1) (1 : PowerSeries ℚ) = 0 by simp]
        ring
    calc f = ((1 - 2 * PowerSeries.X) * PowerSeries.mk (fun k => (2 : ℚ) ^ k)) * f := by
            rw [hinv, one_mul]
      _ = PowerSeries.mk (fun k => (2 : ℚ) ^ k) * ((1 - 2 * PowerSeries.X) * f) := by ring
      _ = PowerSeries.mk (fun k => (2 : ℚ) ^ k) * ((1 - 2 * PowerSeries.X) * g) := by rw [h]
      _ = ((1 - 2 * PowerSeries.X) * PowerSeries.mk (fun k => (2 : ℚ) ^ k)) * g := by ring
      _ = g := by rw [hinv, one_mul]
  have hcancel1 : ∀ {f g : PowerSeries ℚ},
      (1 + PowerSeries.X) * f = (1 + PowerSeries.X) * g → f = g := by
    intro f g h
    let invQ : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) invOneAddX
    have hinv : (1 + PowerSeries.X : PowerSeries ℚ) * invQ = 1 := by
      have hi := congr_arg (PowerSeries.map (Int.castRingHom ℚ)) one_add_X_mul_invOneAddX
      simpa [invQ] using hi
    calc f = ((1 + PowerSeries.X) * invQ) * f := by rw [hinv, one_mul]
      _ = invQ * ((1 + PowerSeries.X) * f) := by ring
      _ = invQ * ((1 + PowerSeries.X) * g) := by rw [h]
      _ = ((1 + PowerSeries.X) * invQ) * g := by ring
      _ = g := by rw [hinv, one_mul]
  have hc_lhs : PowerSeries.coeff n negD1Q = (-oeisA385910 (n + 2) n : ℚ) := by
    simp [negD1Q, oeisA385910DiagSeries, show n + 1 + 1 = n + 2 by omega]
  rw [hc_lhs] at hlag
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hprod1 : (1 + PowerSeries.X : PowerSeries ℚ) *
        (negD1Q.subst tParamQ * PowerSeries.derivative ℚ tParamQ * vParamQ ^ 2) =
        PowerSeries.X * (1 + 3 * PowerSeries.X) ^ 2 := by
      apply hcancel
      calc (1 - 2 * PowerSeries.X) * ((1 + PowerSeries.X) *
              (negD1Q.subst tParamQ * PowerSeries.derivative ℚ tParamQ * vParamQ ^ 2))
          = ((1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ 3 * negD1Q.subst tParamQ) *
              (1 - 2 * PowerSeries.X) := by
              rw [mul_assoc (negD1Q.subst tParamQ), deriv_tParamQ_mul_vParamQ_sq]; ring
        _ = (1 - 2 * PowerSeries.X) * (PowerSeries.X * (1 + 3 * PowerSeries.X) ^ 2) := by
              rw [hparamQ]; ring
    have hc1 := congr_arg (PowerSeries.coeff 1) hprod1
    set W := negD1Q.subst tParamQ * PowerSeries.derivative ℚ tParamQ * vParamQ ^ 2
    have hW0 : PowerSeries.coeff 0 W = 0 := by
      have hc0 := congr_arg (PowerSeries.coeff 0) hprod1
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc0
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, hW0, add_zero,
      PowerSeries.coeff_succ_X_mul] at hc1
    have hrhs1 : PowerSeries.coeff 0 ((1 + 3 * PowerSeries.X : PowerSeries ℚ) ^ 2) = 1 := by
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hrhs1] at hc1
    rw [hc1] at hlag
    have ha1 : oeisA385912 1 = 1 := by simp [oeisA385912]
    rw [ha1]
    exact_mod_cast hlag
  · have hprodn : negD1Q.subst tParamQ * PowerSeries.derivative ℚ tParamQ * vParamQ ^ (n + 1) =
        PowerSeries.X * ((1 + 3 * PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X) ^ (3 * n - 4)) := by
      apply hcancel
      apply hcancel1
      have hv : vParamQ ^ (n + 1) = vParamQ ^ 2 * (1 + PowerSeries.X) ^ (3 * (n - 1)) := by
        unfold vParamQ
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        omega
      have hexp : (1 + PowerSeries.X : PowerSeries ℚ) ^ 3 *
          (1 + PowerSeries.X) ^ (3 * (n - 1)) =
          (1 + PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ (3 * n - 4) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc (1 + PowerSeries.X) * ((1 - 2 * PowerSeries.X) *
              (negD1Q.subst tParamQ * PowerSeries.derivative ℚ tParamQ * vParamQ ^ (n + 1)))
          = (1 + PowerSeries.X) * ((1 - 2 * PowerSeries.X) * (negD1Q.subst tParamQ *
              (PowerSeries.derivative ℚ tParamQ * vParamQ ^ 2) *
                (1 + PowerSeries.X) ^ (3 * (n - 1)))) := by rw [hv]; ring
        _ = (1 - 2 * PowerSeries.X) ^ 2 * negD1Q.subst tParamQ *
              ((1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ (3 * (n - 1))) := by
              rw [deriv_tParamQ_mul_vParamQ_sq]; ring
        _ = ((1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ 3 * negD1Q.subst tParamQ) *
              (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) *
              (1 + PowerSeries.X) ^ (3 * n - 4) := by rw [hexp]; ring
        _ = (1 + PowerSeries.X) * ((1 - 2 * PowerSeries.X) *
              (PowerSeries.X * ((1 + 3 * PowerSeries.X) ^ 2 *
                (1 + PowerSeries.X) ^ (3 * n - 4)))) := by rw [hparamQ]; ring
    rw [hprodn] at hlag
    set P := (1 + PowerSeries.X : PowerSeries ℚ) ^ (3 * n - 4)
    have hexpand : (1 + 3 * PowerSeries.X : PowerSeries ℚ) ^ 2 * P =
        P + PowerSeries.C 6 * (PowerSeries.X * P) +
          PowerSeries.C 9 * (PowerSeries.X ^ 2 * P) := by
      simp only [map_ofNat]; ring
    have hcn : PowerSeries.coeff n (PowerSeries.X * ((1 + 3 * PowerSeries.X) ^ 2 * P)) =
        (oeisA385912 n : ℚ) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, PowerSeries.coeff_succ_X_mul]
      rw [hexpand, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        coeff_one_add_X_pow_Q]
      have hx1 : PowerSeries.coeff (n - 1) (PowerSeries.X * P) =
          (Nat.choose (3 * n - 4) (n - 2) : ℚ) := by
        have h1 : n - 1 = (n - 2) + 1 := by omega
        rw [h1, PowerSeries.coeff_succ_X_mul, coeff_one_add_X_pow_Q]
      have hx2 : PowerSeries.coeff (n - 1) (PowerSeries.X ^ 2 * P) =
          ((if 3 ≤ n then Nat.choose (3 * n - 4) (n - 3) else 0 : ℕ) : ℚ) := by
        rw [coeff_X_pow_mul_gen]
        by_cases h3 : 3 ≤ n
        · rw [if_pos (by omega), if_pos h3, show n - 1 - 2 = n - 3 by omega,
            coeff_one_add_X_pow_Q]
        · rw [if_neg (by omega), if_neg h3, Nat.cast_zero]
      rw [hx1, hx2, (oeisA385912_closed_forms n hn2).2.2.1]
      push_cast
      ring
    rw [hcn] at hlag
    exact_mod_cast hlag

/-- Generating-series equality `sum_{n >= 1} a(n) t^n = -D_1(t)` and equivalence with the
functional-equation specification `IsOeisA385912Term`. -/
theorem oeisA385912Series_eq_neg_diagOne :
    oeisA385912Series = -oeisA385910DiagSeries 1 ∧
      ∀ (n : ℕ) (z : ℤ), 1 ≤ n → (IsOeisA385912Term n z ↔ z = (oeisA385912 n : ℤ)) := by
  refine ⟨PowerSeries.ext fun n => ?_, fun n z hn => ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [oeisA385912Series, oeisA385912, oeisA385910DiagSeries, oeisA385910_col_zero]
    · simp only [oeisA385912Series, oeisA385910DiagSeries, map_neg, PowerSeries.coeff_mk,
        show n + 1 + 1 = n + 2 by omega]
      exact (oeisA385912_eq_neg_subdiag n (by omega)).symm
  · constructor
    · intro hz
      have h := hz oeisA385910Series isOeisA385910Series_oeisA385910Series
      change z = -oeisA385910 (n + 2) n at h
      exact h.trans (oeisA385912_eq_neg_subdiag n hn)
    · rintro rfl A hA
      have hAeq : A = oeisA385910Series :=
        eq_of_isOeisA385910Series hA isOeisA385910Series_oeisA385910Series
      rw [hAeq]
      exact (oeisA385912_eq_neg_subdiag n hn).symm

/-- Certified initial terms `a(1)` through `a(10)` of OEIS A385912:
`1, 8, 49, 296, 1815, 11284, 70924, 449616, 2869779, 18418400`. -/
theorem oeisA385912_initial_values :
    oeisA385912 1 = 1 ∧ oeisA385912 2 = 8 ∧ oeisA385912 3 = 49 ∧
      oeisA385912 4 = 296 ∧ oeisA385912 5 = 1815 ∧ oeisA385912 6 = 11284 ∧
      oeisA385912 7 = 70924 ∧ oeisA385912 8 = 449616 ∧ oeisA385912 9 = 2869779 ∧
      oeisA385912 10 = 18418400 := by
  norm_num [oeisA385912, Nat.choose]

/-- First-order P-recursive identity for OEIS A385912: for every `n >= 2`,
`2n * (2n + 1) * (25n - 26) * a(n + 1) = 3 * (3n - 2) * (3n - 1) * (25n - 1) * a(n)`. -/
theorem oeisA385912_recurrence (n : ℕ) (hn : 2 ≤ n) :
    2 * n * (2 * n + 1) * (25 * n - 26) * oeisA385912 (n + 1) =
      3 * (3 * n - 2) * (3 * n - 1) * (25 * n - 1) * oeisA385912 n := by
  have hfn := (oeisA385912_closed_forms n hn).1
  have hfn1 := (oeisA385912_closed_forms (n + 1) (by omega)).1
  rw [show 3 * (n + 1) - 2 = 3 * n + 1 by omega,
    show 25 * (n + 1) - 26 = 25 * n - 1 by omega,
    show n + 1 - 1 = n by omega] at hfn1
  have hch : n * (2 * n) * (2 * n + 1) * Nat.choose (3 * n + 1) n =
      (3 * n - 1) * (3 * n) * (3 * n + 1) * Nat.choose (3 * n - 2) (n - 1) := by
    have h1 : (n - 1 + 1) * Nat.choose (3 * n - 2 + 1) (n - 1 + 1) =
        (3 * n - 2 + 1) * Nat.choose (3 * n - 2) (n - 1) := by
      linarith [Nat.add_one_mul_choose_eq (3 * n - 2) (n - 1)]
    rw [show n - 1 + 1 = n by omega, show 3 * n - 2 + 1 = 3 * n - 1 by omega] at h1
    have h2 : Nat.choose (3 * n) n * (3 * n - n) = (3 * n) * Nat.choose (3 * n - 1) n := by
      have hs := Nat.add_one_mul_choose_eq (3 * n - 1) (2 * n - 1)
      have hc1 : Nat.choose (3 * n) (2 * n) = Nat.choose (3 * n) n := by
        rw [← Nat.choose_symm (show n ≤ 3 * n by omega), show 3 * n - n = 2 * n by omega]
      have hc2 : Nat.choose (3 * n - 1) (2 * n - 1) = Nat.choose (3 * n - 1) n := by
        rw [← Nat.choose_symm (show n ≤ 3 * n - 1 by omega),
          show 3 * n - 1 - n = 2 * n - 1 by omega]
      rw [show 2 * n - 1 + 1 = 2 * n by omega, show 3 * n - 1 + 1 = 3 * n by omega,
        hc1, hc2] at hs
      rw [show 3 * n - n = 2 * n by omega]
      linarith
    rw [show 3 * n - n = 2 * n by omega] at h2
    have h3 : (2 * n + 1) * Nat.choose (3 * n + 1) n = (3 * n + 1) * Nat.choose (3 * n) n := by
      have hs := Nat.add_one_mul_choose_eq (3 * n) (2 * n)
      have hc1 : Nat.choose (3 * n + 1) (2 * n + 1) = Nat.choose (3 * n + 1) n := by
        rw [← Nat.choose_symm (show n ≤ 3 * n + 1 by omega),
          show 3 * n + 1 - n = 2 * n + 1 by omega]
      have hc2 : Nat.choose (3 * n) (2 * n) = Nat.choose (3 * n) n := by
        rw [← Nat.choose_symm (show n ≤ 3 * n by omega), show 3 * n - n = 2 * n by omega]
      rw [hc1, hc2] at hs
      linarith
    calc n * (2 * n) * (2 * n + 1) * Nat.choose (3 * n + 1) n
        = n * (2 * n) * ((2 * n + 1) * Nat.choose (3 * n + 1) n) := by ring
      _ = (3 * n + 1) * n * (Nat.choose (3 * n) n * (2 * n)) := by rw [h3]; ring
      _ = (3 * n + 1) * (3 * n) * (n * Nat.choose (3 * n - 1) n) := by rw [h2]; ring
      _ = (3 * n - 1) * (3 * n) * (3 * n + 1) * Nat.choose (3 * n - 2) (n - 1) := by
            rw [h1]; ring
  have hbig : 3 * n * (3 * n + 1) * (3 * n - 2) *
      (2 * n * (2 * n + 1) * (25 * n - 26) * oeisA385912 (n + 1)) =
      3 * n * (3 * n + 1) * (3 * n - 2) *
      (3 * (3 * n - 2) * (3 * n - 1) * (25 * n - 1) * oeisA385912 n) := by
    calc 3 * n * (3 * n + 1) * (3 * n - 2) *
            (2 * n * (2 * n + 1) * (25 * n - 26) * oeisA385912 (n + 1))
        = n * (3 * n - 2) * (2 * n) * (2 * n + 1) * (25 * n - 26) *
            (3 * (3 * n + 1) * oeisA385912 (n + 1)) := by ring
      _ = (3 * n - 2) * (25 * n - 26) * (25 * n - 1) *
            (n * (2 * n) * (2 * n + 1) * Nat.choose (3 * n + 1) n) := by rw [hfn1]; ring
      _ = n * (3 * n + 1) * (3 * n - 2) * (3 * n - 1) * (25 * n - 1) *
            ((25 * n - 26) * Nat.choose (3 * n - 2) (n - 1)) * 3 := by rw [hch]; ring
      _ = 3 * n * (3 * n + 1) * (3 * n - 2) *
            (3 * (3 * n - 2) * (3 * n - 1) * (25 * n - 1) * oeisA385912 n) := by
            rw [← hfn]; ring
  have hpos : 0 < 3 * n * (3 * n + 1) * (3 * n - 2) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  exact Nat.eq_of_mul_eq_mul_left hpos hbig

/-- Strict positivity of `a(n)` for every `n >= 1` and two-sided consecutive-term growth bounds
`6 * a(n) < a(n + 1)` and `4 * a(n + 1) < 27 * a(n)` for every `n >= 2` (sharp in index threshold
since `a(2) = 8 = 8 * a(1)` exceeds `(27 / 4) * a(1)`). -/
theorem oeisA385912_pos_and_ratio_bounds :
    (∀ n : ℕ, 1 ≤ n → 0 < oeisA385912 n) ∧
      ∀ n : ℕ, 2 ≤ n →
        6 * oeisA385912 n < oeisA385912 (n + 1) ∧
          4 * oeisA385912 (n + 1) < 27 * oeisA385912 n := by
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < oeisA385912 n := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [oeisA385912]
    · rw [(oeisA385912_closed_forms n hn2).2.2.1]
      have hch : 0 < Nat.choose (3 * n - 4) (n - 1) := Nat.choose_pos (by omega)
      omega
  refine ⟨hpos, fun n hn => ?_⟩
  have hrec := oeisA385912_recurrence n hn
  have han : 0 < oeisA385912 n := hpos n (by omega)
  have hlow_poly : 6 * (2 * n * (2 * n + 1) * (25 * n - 26)) <
      3 * (3 * n - 2) * (3 * n - 1) * (25 * n - 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · norm_num
    · set k := n - 3
      have hkz : (3 : ℤ) * (3 * (k + 3) - 2) * (3 * (k + 3) - 1) * (25 * (k + 3) - 1) -
          6 * (2 * (k + 3) * (2 * (k + 3) + 1) * (25 * (k + 3) - 26)) =
          75 * (k : ℤ) ^ 3 + 297 * (k : ℤ) ^ 2 + 246 * (k : ℤ) + 84 := by ring
      have hpos_k : (0 : ℤ) < 75 * (k : ℤ) ^ 3 + 297 * (k : ℤ) ^ 2 + 246 * (k : ℤ) + 84 := by
        have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
        have hk2 : (0 : ℤ) ≤ (k : ℤ) ^ 2 := sq_nonneg _
        have hk3 : (0 : ℤ) ≤ (k : ℤ) ^ 3 := pow_nonneg hk0 3
        linarith
      rw [show n = k + 3 by omega]
      zify [show 2 ≤ 3 * (k + 3) by omega, show 1 ≤ 3 * (k + 3) by omega,
        show 26 ≤ 25 * (k + 3) by omega, show 1 ≤ 25 * (k + 3) by omega]
      linarith
  have hhigh_poly : 4 * (3 * (3 * n - 2) * (3 * n - 1) * (25 * n - 1)) <
      27 * (2 * n * (2 * n + 1) * (25 * n - 26)) := by
    set m := n - 2
    have hmz : (27 : ℤ) * (2 * (m + 2) * (2 * (m + 2) + 1) * (25 * (m + 2) - 26)) -
        4 * (3 * (3 * (m + 2) - 2) * (3 * (m + 2) - 1) * (25 * (m + 2) - 1)) =
        1350 * (m : ℤ) ^ 2 + 3288 * (m : ℤ) + 1200 := by ring
    have hpos_m : (0 : ℤ) < 1350 * (m : ℤ) ^ 2 + 3288 * (m : ℤ) + 1200 := by
      have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
      have hm2 : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
      linarith
    rw [show n = m + 2 by omega]
    zify [show 2 ≤ 3 * (m + 2) by omega, show 1 ≤ 3 * (m + 2) by omega,
      show 26 ≤ 25 * (m + 2) by omega, show 1 ≤ 25 * (m + 2) by omega]
    linarith
  set D := 2 * n * (2 * n + 1) * (25 * n - 26)
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  constructor
  · have hmul : D * (6 * oeisA385912 n) < D * oeisA385912 (n + 1) := by
      calc D * (6 * oeisA385912 n) = (6 * D) * oeisA385912 n := by ring
        _ < (3 * (3 * n - 2) * (3 * n - 1) * (25 * n - 1)) * oeisA385912 n :=
              Nat.mul_lt_mul_of_pos_right hlow_poly han
        _ = D * oeisA385912 (n + 1) := hrec.symm
    exact Nat.lt_of_mul_lt_mul_left hmul
  · have hmul : D * (4 * oeisA385912 (n + 1)) < D * (27 * oeisA385912 n) := by
      calc D * (4 * oeisA385912 (n + 1)) = 4 * (D * oeisA385912 (n + 1)) := by ring
        _ = (4 * (3 * (3 * n - 2) * (3 * n - 1) * (25 * n - 1))) * oeisA385912 n := by
              rw [hrec]; ring
        _ < (27 * D) * oeisA385912 n := Nat.mul_lt_mul_of_pos_right hhigh_poly han
        _ = D * (27 * oeisA385912 n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Asymptotic consecutive-term ratio limit `lim_{n -> infinity} a(n + 1) / a(n) = 27 / 4`. -/
theorem tendsto_oeisA385912_ratio :
    Filter.Tendsto (fun n : ℕ => (oeisA385912 (n + 1) : ℝ) / (oeisA385912 n : ℝ))
      Filter.atTop (nhds (27 / 4)) := by
  have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have haf : ∀ a b : ℝ,
      Filter.Tendsto (fun n : ℕ => a + b * ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds a) := by
    intro a b
    simpa using tendsto_const_nhds.add (hinv.const_mul b)
  let num : ℕ → ℝ := fun n =>
    3 * (3 - 2 * (1 / (n : ℝ))) * (3 - 1 * (1 / (n : ℝ))) * (25 - 1 * (1 / (n : ℝ)))
  let den : ℕ → ℝ := fun n =>
    2 * (2 + 1 * (1 / (n : ℝ))) * (25 - 26 * (1 / (n : ℝ)))
  have hnum : Filter.Tendsto num Filter.atTop (nhds (3 * 3 * 3 * 25)) := by
    have h1 := haf 3 (-2)
    have h2 := haf 3 (-1)
    have h3 := haf 25 (-1)
    have hp := ((tendsto_const_nhds (x := (3 : ℝ)).mul h1).mul h2).mul h3
    convert hp using 2 with n
    simp only [num]
    ring
  have hden : Filter.Tendsto den Filter.atTop (nhds (2 * 2 * 25)) := by
    have h1 := haf 2 1
    have h2 := haf 25 (-26)
    have hp := (tendsto_const_nhds (x := (2 : ℝ)).mul h1).mul h2
    convert hp using 2 with n
    simp only [den]
    ring
  have hquot : Filter.Tendsto (fun n : ℕ => num n / den n) Filter.atTop (nhds (27 / 4)) := by
    have h : Filter.Tendsto (fun n : ℕ => num n / den n) Filter.atTop
        (nhds ((3 * 3 * 3 * 25 : ℝ) / (2 * 2 * 25))) := hnum.div hden (by norm_num)
    rwa [show ((3 * 3 * 3 * 25 : ℝ) / (2 * 2 * 25)) = 27 / 4 by norm_num] at h
  refine hquot.congr' ?_
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨{n : ℕ | 2 ≤ n}, Filter.mem_atTop 2, fun n hn => ?_⟩
  change 2 ≤ n at hn
  have hrec : (2 * (n : ℝ) * (2 * n + 1) * (25 * n - 26)) * (oeisA385912 (n + 1) : ℝ) =
      (3 * (3 * (n : ℝ) - 2) * (3 * n - 1) * (25 * n - 1)) * (oeisA385912 n : ℝ) := by
    have h := oeisA385912_recurrence n hn
    have hcast : ((2 * n * (2 * n + 1) * (25 * n - 26) * oeisA385912 (n + 1) : ℕ) : ℝ) =
        ((3 * (3 * n - 2) * (3 * n - 1) * (25 * n - 1) * oeisA385912 n : ℕ) : ℝ) :=
      congr_arg Nat.cast h
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub (show 26 ≤ 25 * n by omega), Nat.cast_sub (show 2 ≤ 3 * n by omega),
      Nat.cast_sub (show 1 ≤ 3 * n by omega), Nat.cast_sub (show 1 ≤ 25 * n by omega)] at hcast
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have han_ne : (oeisA385912 n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (oeisA385912_pos_and_ratio_bounds.1 n (by omega)))
  have h25 : (0 : ℝ) < 25 * (n : ℝ) - 26 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnum_eq : (n : ℝ) ^ 3 * num n = 3 * (3 * (n : ℝ) - 2) * (3 * n - 1) * (25 * n - 1) := by
    simp only [num]
    field_simp
  have hden_eq : (n : ℝ) ^ 3 * den n = 2 * (n : ℝ) * (2 * n + 1) * (25 * n - 26) := by
    simp only [den]
    field_simp
  have hden_big_ne : (2 * (n : ℝ) * (2 * n + 1) * (25 * n - 26)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn_ne) (by linarith)) (ne_of_gt h25)
  have hden_ne : den n ≠ 0 := fun hz => hden_big_ne (by rw [← hden_eq, hz, mul_zero])
  rw [div_eq_div_iff hden_ne han_ne]
  have hmul : (n : ℝ) ^ 3 * (num n * (oeisA385912 n : ℝ)) =
      (n : ℝ) ^ 3 * ((oeisA385912 (n + 1) : ℝ) * den n) := by
    calc (n : ℝ) ^ 3 * (num n * (oeisA385912 n : ℝ))
        = ((n : ℝ) ^ 3 * num n) * (oeisA385912 n : ℝ) := by ring
      _ = (2 * (n : ℝ) * (2 * n + 1) * (25 * n - 26)) * (oeisA385912 (n + 1) : ℝ) := by
            rw [hnum_eq, ← hrec]
      _ = (n : ℝ) ^ 3 * ((oeisA385912 (n + 1) : ℝ) * den n) := by rw [← hden_eq]; ring
  exact mul_left_cancel₀ (pow_ne_zero 3 hn_ne) hmul

private theorem diagTwo_master_eq :
    let D0 := oeisA385910DiagSeries 0
    let D1 := oeisA385910DiagSeries 1
    let D2 := oeisA385910DiagSeries 2
    let S20 : PowerSeries ℤ := 1 + 2 * PowerSeries.X * D0 ^ 2
    let S30 : PowerSeries ℤ := 1 + 3 * PowerSeries.X * D0 ^ 3
    (1 - 3 * PowerSeries.X * D0 ^ 2) * D2 =
      3 * PowerSeries.X * D0 * D1 ^ 2 -
        PowerSeries.X * S20 * (1 + 10 * PowerSeries.X * D0 ^ 2) * D1 -
        3 * PowerSeries.X ^ 2 * D0 * S20 ^ 3 +
        PowerSeries.X * S30 ^ 2 := by
  set D0 := oeisA385910DiagSeries 0
  set D1 := oeisA385910DiagSeries 1
  set D2 := oeisA385910DiagSeries 2
  have ht10 : oeisA385910 1 0 = 1 := by simp [oeisA385910_col_zero]
  have ht20 : oeisA385910 2 0 = 0 := by simp [oeisA385910_col_zero]
  have ht21 : oeisA385910 2 1 = 1 := by
    have h := oeisA385910_main_diag 1
    norm_num at h
    omega
  have ht32 : oeisA385910 3 2 = 3 := by
    have h := oeisA385910_main_diag 2
    norm_num [Nat.choose] at h
    omega
  have hd0 : PowerSeries.coeff 0 diagBiv = D0 := by simp [diagBiv, D0]
  have hd1 : PowerSeries.coeff 1 diagBiv = D1 := by simp [diagBiv, D1]
  have hd2 : PowerSeries.coeff 2 diagBiv = D2 := by simp [diagBiv, D2]
  have hB2_0 : PowerSeries.coeff 0 (diagBiv ^ 2) = D0 ^ 2 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff, hd0]
  have hB2_1 : PowerSeries.coeff 1 (diagBiv ^ 2) = 2 * D0 * D1 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1]
    ring
  have hB2_2 : PowerSeries.coeff 2 (diagBiv ^ 2) = 2 * D0 * D2 + D1 ^ 2 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1, hd2]
    ring
  have hB3_2 : PowerSeries.coeff 2 (diagBiv ^ 3) = 3 * D0 ^ 2 * D2 + 3 * D0 * D1 ^ 2 := by
    rw [pow_succ diagBiv 2, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hB2_0, hB2_1, hB2_2, hd0, hd1, hd2]
    ring
  set S20 := 1 + 2 * PowerSeries.X * D0 ^ 2
  set S30 := 1 + 3 * PowerSeries.X * D0 ^ 3
  have hs2_0 : PowerSeries.coeff 0 s2Biv = S20 := by
    have hrew : (2 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 2 =
        PowerSeries.C (2 * PowerSeries.X) * diagBiv ^ 2 := by simp [map_mul, map_ofNat]
    rw [s2Biv, hrew, map_add, PowerSeries.coeff_C_mul, hB2_0]
    simp [S20, mul_assoc]
  have hs2_1 : PowerSeries.coeff 1 s2Biv = 4 * PowerSeries.X * D0 * D1 := by
    have hrew : (2 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 2 =
        PowerSeries.C (2 * PowerSeries.X) * diagBiv ^ 2 := by simp [map_mul, map_ofNat]
    rw [s2Biv, hrew, map_add, show PowerSeries.coeff 1 (1 : PowerSeries (PowerSeries ℤ)) = 0
      by simp, zero_add, PowerSeries.coeff_C_mul, hB2_1]
    ring
  have hs2_2 : PowerSeries.coeff 2 s2Biv = 4 * PowerSeries.X * D0 * D2 +
      2 * PowerSeries.X * D1 ^ 2 := by
    have hrew : (2 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 2 =
        PowerSeries.C (2 * PowerSeries.X) * diagBiv ^ 2 := by simp [map_mul, map_ofNat]
    rw [s2Biv, hrew, map_add, show PowerSeries.coeff 2 (1 : PowerSeries (PowerSeries ℤ)) = 0
      by simp, zero_add, PowerSeries.coeff_C_mul, hB2_2]
    ring
  have hs3_0 : PowerSeries.coeff 0 s3Biv = S30 := by
    have hrew : (3 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 3 =
        PowerSeries.C (3 * PowerSeries.X) * diagBiv ^ 3 := by simp [map_mul, map_ofNat]
    rw [s3Biv, hrew, map_add, PowerSeries.coeff_C_mul,
      show PowerSeries.coeff 0 (diagBiv ^ 3) = D0 ^ 3 by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hd0]]
    simp [S30, mul_assoc]
  have hs3_2 : PowerSeries.coeff 2 s3Biv =
      9 * PowerSeries.X * D0 ^ 2 * D2 + 9 * PowerSeries.X * D0 * D1 ^ 2 := by
    have hrew : (3 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 3 =
        PowerSeries.C (3 * PowerSeries.X) * diagBiv ^ 3 := by simp [map_mul, map_ofNat]
    rw [s3Biv, hrew, map_add, show PowerSeries.coeff 2 (1 : PowerSeries (PowerSeries ℤ)) = 0
      by simp, zero_add, PowerSeries.coeff_C_mul, hB3_2]
    ring
  have hm2 := master_diag_eq 2
  unfold diagSubstTrunc at hm2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hm2
  rw [ht10, ht20, ht21, ht32] at hm2
  norm_num at hm2
  simp only [mul_add, map_add] at hm2
  have hl0 : PowerSeries.coeff 2 (diagBiv * s2Biv) =
      (1 + 6 * PowerSeries.X * D0 ^ 2) * D2 + 6 * PowerSeries.X * D0 * D1 ^ 2 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hd0, hd1, hd2, hs2_0, hs2_1, hs2_2]
    simp only [S20]
    ring
  have hl1 : PowerSeries.coeff 2 (diagBiv * (PowerSeries.C PowerSeries.X *
      (PowerSeries.X * s2Biv ^ 2))) =
      PowerSeries.X * S20 * (1 + 10 * PowerSeries.X * D0 ^ 2) * D1 := by
    have hrew : diagBiv * (PowerSeries.C PowerSeries.X * (PowerSeries.X * s2Biv ^ 2)) =
        PowerSeries.X * (PowerSeries.C PowerSeries.X * (diagBiv * s2Biv ^ 2)) := by ring
    have hs2sq0 : PowerSeries.coeff 0 (s2Biv ^ 2) = S20 ^ 2 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hs2_0]
    have hs2sq1 : PowerSeries.coeff 1 (s2Biv ^ 2) =
        8 * PowerSeries.X * S20 * D0 * D1 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one, hs2_0, hs2_1]
      ring
    rw [hrew, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, hd0, hd1, hs2sq0, hs2sq1]
    simp only [S20]
    ring
  have hl2 : PowerSeries.coeff 2 (diagBiv *
      (PowerSeries.C (PowerSeries.C 3 * PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 * s2Biv ^ 3))) =
      3 * PowerSeries.X ^ 2 * D0 * S20 ^ 3 := by
    have hrew : diagBiv * (PowerSeries.C (PowerSeries.C 3 * PowerSeries.X ^ 2) *
        (PowerSeries.X ^ 2 * s2Biv ^ 3)) =
        PowerSeries.X ^ 2 * (PowerSeries.C (PowerSeries.C 3 * PowerSeries.X ^ 2) *
          (diagBiv * s2Biv ^ 3)) := by ring
    rw [hrew, coeff_X_pow_mul_gen, if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hd0, hs2_0]
    simp only [map_ofNat]
    ring
  have hr1 : PowerSeries.coeff 2 (PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 * s3Biv ^ 2))
      = PowerSeries.X * S30 ^ 2 := by
    rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen, if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hs3_0]
  rw [PowerSeries.coeff_C_mul] at hr1
  rw [show PowerSeries.C (3 : PowerSeries ℤ) * PowerSeries.C PowerSeries.X ^ 2 =
    PowerSeries.C (PowerSeries.C 3 * PowerSeries.X ^ 2) by
      rw [← map_pow, ← map_mul]; rfl] at hm2
  rw [hl0, hl1, hl2, hs3_2, hr1] at hm2
  have hD2eq : (1 - 3 * PowerSeries.X * D0 ^ 2) * D2 =
      3 * PowerSeries.X * D0 * D1 ^ 2 -
        PowerSeries.X * S20 * (1 + 10 * PowerSeries.X * D0 ^ 2) * D1 -
        3 * PowerSeries.X ^ 2 * D0 * S20 ^ 3 + PowerSeries.X * S30 ^ 2 := by
    calc (1 - 3 * PowerSeries.X * D0 ^ 2) * D2
        = ((1 + 6 * PowerSeries.X * D0 ^ 2) * D2 + 6 * PowerSeries.X * D0 * D1 ^ 2 +
            PowerSeries.X * S20 * (1 + 10 * PowerSeries.X * D0 ^ 2) * D1 +
            3 * PowerSeries.X ^ 2 * D0 * S20 ^ 3) -
            (9 * PowerSeries.X * D0 ^ 2 * D2 + 9 * PowerSeries.X * D0 * D1 ^ 2) -
            PowerSeries.X * S20 * (1 + 10 * PowerSeries.X * D0 ^ 2) * D1 -
            3 * PowerSeries.X ^ 2 * D0 * S20 ^ 3 + 3 * PowerSeries.X * D0 * D1 ^ 2 := by ring
      _ = 3 * PowerSeries.X * D0 * D1 ^ 2 -
            PowerSeries.X * S20 * (1 + 10 * PowerSeries.X * D0 ^ 2) * D1 -
            3 * PowerSeries.X ^ 2 * D0 * S20 ^ 3 + PowerSeries.X * S30 ^ 2 := by
            rw [hm2]; ring
  exact hD2eq

/-- Exact rational parameterization of the second subdiagonal generating series
`D_2(t) = sum_{n >= 0} T(n + 3, n) t^n` of OEIS A385910 under `t(u) = u * (1 + u)^{-3}`:
`(1 - 2u)^3 * (1 + u)^7 * D_2(t(u)) = u * (1 + 3u) * Q_8(u)` with `Q_8(1 / 2) = 375 / 32 != 0`
(demonstrating that the pole at `u = 1 / 2` is genuine of exact order `3`). -/
theorem oeisA385910DiagSeries_two_param :
    (1 - 2 * PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 7 *
        (oeisA385910DiagSeries 2).subst ternaryParamSeries =
      PowerSeries.X * (1 + 3 * PowerSeries.X) * (secondSubdiagNumerPoly : PowerSeries ℤ) ∧
      Polynomial.eval (1 / 2 : ℚ)
        (Polynomial.map (Int.castRingHom ℚ) secondSubdiagNumerPoly) = 375 / 32 := by
  refine ⟨?_, ?_⟩
  · set D0 := oeisA385910DiagSeries 0
    set D1 := oeisA385910DiagSeries 1
    set D2 := oeisA385910DiagSeries 2
    let S20 : PowerSeries ℤ := 1 + 2 * PowerSeries.X * D0 ^ 2
    let S30 : PowerSeries ℤ := 1 + 3 * PowerSeries.X * D0 ^ 3
    have hD2eq : (1 - 3 * PowerSeries.X * D0 ^ 2) * D2 =
        3 * PowerSeries.X * D0 * D1 ^ 2 -
          PowerSeries.X * S20 * (1 + 10 * PowerSeries.X * D0 ^ 2) * D1 -
          3 * PowerSeries.X ^ 2 * D0 * S20 ^ 3 +
          PowerSeries.X * S30 ^ 2 := diagTwo_master_eq
    set t := ternaryParamSeries
    let u : PowerSeries ℤ := PowerSeries.X
    set U : PowerSeries ℤ := 1 + u
    set W : PowerSeries ℤ := 1 - 2 * u
    have hs : PowerSeries.HasSubst t := hasSubst_of_coeff_zero coeff_zero_ternaryParam
    have hUt : U ^ 3 * t = u := one_add_X_cubed_mul_ternaryParam
    have hD0u : D0.subst t = U := diagZero_subst_ternaryParam
    have hD1u : W * U ^ 3 * D1.subst t = -(u * (1 + 3 * u) ^ 2) := diagOne_subst_ternaryParam
    have hsubC : ∀ c : ℤ, (PowerSeries.C c : PowerSeries ℤ).subst t = PowerSeries.C c := fun c => by
      simpa using PowerSeries.subst_C (S := ℤ) (a := t) c
    have hsub1 : (1 : PowerSeries ℤ).subst t = 1 := by simpa using hsubC 1
    have hsub2 : (2 : PowerSeries ℤ).subst t = 2 := by simpa using hsubC 2
    have hsub3 : (3 : PowerSeries ℤ).subst t = 3 := by simpa using hsubC 3
    have hsub10 : (10 : PowerSeries ℤ).subst t = 10 := by simpa using hsubC 10
    have hS20u : U * S20.subst t = 1 + 3 * u := by
      have hs2 : S20.subst t = 1 + 2 * t * U ^ 2 := by
        simp only [S20, PowerSeries.subst_add hs, PowerSeries.subst_mul hs,
          PowerSeries.subst_pow hs, PowerSeries.subst_X hs, hsub1, hsub2, hD0u]
      rw [hs2]
      calc U * (1 + 2 * t * U ^ 2) = U + 2 * (U ^ 3 * t) := by ring
        _ = (1 + u) + 2 * u := by rw [hUt]
        _ = 1 + 3 * u := by ring
    have hS30u : S30.subst t = 1 + 3 * u := by
      have hs3 : S30.subst t = 1 + 3 * t * U ^ 3 := by
        simp only [S30, PowerSeries.subst_add hs, PowerSeries.subst_mul hs,
          PowerSeries.subst_pow hs, PowerSeries.subst_X hs, hsub1, hsub3, hD0u]
      rw [hs3]
      calc 1 + 3 * t * U ^ 3 = 1 + 3 * (U ^ 3 * t) := by ring
        _ = 1 + 3 * u := by rw [hUt]
    have h10u : U * (1 + 10 * PowerSeries.X * D0 ^ 2).subst t = 1 + 11 * u := by
      have h10 : (1 + 10 * PowerSeries.X * D0 ^ 2).subst t = 1 + 10 * t * U ^ 2 := by
        simp only [PowerSeries.subst_add hs, PowerSeries.subst_mul hs,
          PowerSeries.subst_pow hs, PowerSeries.subst_X hs, hsub1, hsub10, hD0u]
      rw [h10]
      calc U * (1 + 10 * t * U ^ 2) = U + 10 * (U ^ 3 * t) := by ring
        _ = (1 + u) + 10 * u := by rw [hUt]
        _ = 1 + 11 * u := by ring
    have h13u : U * (1 - 3 * PowerSeries.X * D0 ^ 2).subst t = W := by
      have h13 : (1 - 3 * PowerSeries.X * D0 ^ 2).subst t = 1 - 3 * t * U ^ 2 := by
        simp only [PowerSeries.subst_sub hs, PowerSeries.subst_mul hs,
          PowerSeries.subst_pow hs, PowerSeries.subst_X hs, hsub1, hsub3, hD0u]
      rw [h13]
      calc U * (1 - 3 * t * U ^ 2) = U - 3 * (U ^ 3 * t) := by ring
        _ = (1 + u) - 3 * u := by rw [hUt]
        _ = W := by simp only [W]; ring
    have hsub := congr_arg (fun F => W ^ 2 * U ^ 8 * F.subst t) hD2eq
    have hring_lhs : ∀ (a b : PowerSeries ℤ),
        U * a = W → W ^ 2 * U ^ 8 * (a * b) = W ^ 3 * U ^ 7 * b := fun a b hab => by
      calc W ^ 2 * U ^ 8 * (a * b) = W ^ 2 * (U * a) * U ^ 7 * b := by ring
        _ = W ^ 2 * W * U ^ 7 * b := by rw [hab]
        _ = W ^ 3 * U ^ 7 * b := by ring
    rw [PowerSeries.subst_mul hs, hring_lhs _ _ h13u] at hsub
    rw [hsub, PowerSeries.subst_add hs, PowerSeries.subst_sub hs, PowerSeries.subst_sub hs]
    have ht1 : W ^ 2 * U ^ 8 * (3 * PowerSeries.X * D0 * D1 ^ 2).subst t =
        3 * u ^ 3 * (1 + 3 * u) ^ 4 := by
      rw [PowerSeries.subst_mul hs, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs,
        PowerSeries.subst_pow hs, PowerSeries.subst_X hs, hsub3, hD0u]
      have hr : ∀ a : PowerSeries ℤ, W * U ^ 3 * a = -(u * (1 + 3 * u) ^ 2) →
          W ^ 2 * U ^ 8 * (3 * t * U * a ^ 2) = 3 * u ^ 3 * (1 + 3 * u) ^ 4 := fun a ha => by
        calc W ^ 2 * U ^ 8 * (3 * t * U * a ^ 2)
            = 3 * (U ^ 3 * t) * (W * U ^ 3 * a) ^ 2 := by ring
          _ = 3 * u * (-(u * (1 + 3 * u) ^ 2)) ^ 2 := by rw [hUt, ha]
          _ = 3 * u ^ 3 * (1 + 3 * u) ^ 4 := by ring
      exact hr _ hD1u
    have ht2 : W ^ 2 * U ^ 8 *
        (PowerSeries.X * S20 * (1 + 10 * PowerSeries.X * D0 ^ 2) * D1).subst t =
        -(W * u ^ 2 * (1 + 3 * u) ^ 3 * (1 + 11 * u)) := by
      rw [PowerSeries.subst_mul hs, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs,
        PowerSeries.subst_X hs]
      have hr : ∀ a b c : PowerSeries ℤ,
          U * a = 1 + 3 * u → U * b = 1 + 11 * u → W * U ^ 3 * c = -(u * (1 + 3 * u) ^ 2) →
          W ^ 2 * U ^ 8 * (t * a * b * c) = -(W * u ^ 2 * (1 + 3 * u) ^ 3 * (1 + 11 * u)) :=
        fun a b c ha hb hc => by
          calc W ^ 2 * U ^ 8 * (t * a * b * c)
              = W * (U ^ 3 * t) * (U * a) * (U * b) * (W * U ^ 3 * c) := by ring
            _ = -(W * u ^ 2 * (1 + 3 * u) ^ 3 * (1 + 11 * u)) := by rw [hUt, ha, hb, hc]; ring
      exact hr _ _ _ hS20u h10u hD1u
    have ht3 : W ^ 2 * U ^ 8 * (3 * PowerSeries.X ^ 2 * D0 * S20 ^ 3).subst t =
        3 * W ^ 2 * u ^ 2 * (1 + 3 * u) ^ 3 := by
      rw [PowerSeries.subst_mul hs, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs,
        PowerSeries.subst_pow hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs, hsub3, hD0u]
      have hr : ∀ a : PowerSeries ℤ, U * a = 1 + 3 * u →
          W ^ 2 * U ^ 8 * (3 * t ^ 2 * U * a ^ 3) = 3 * W ^ 2 * u ^ 2 * (1 + 3 * u) ^ 3 :=
        fun a ha => by
          calc W ^ 2 * U ^ 8 * (3 * t ^ 2 * U * a ^ 3)
              = 3 * W ^ 2 * (U ^ 3 * t) ^ 2 * (U * a) ^ 3 := by ring
            _ = 3 * W ^ 2 * u ^ 2 * (1 + 3 * u) ^ 3 := by rw [hUt, ha]
      exact hr _ hS20u
    have ht4 : W ^ 2 * U ^ 8 * (PowerSeries.X * S30 ^ 2).subst t =
        W ^ 2 * U ^ 5 * u * (1 + 3 * u) ^ 2 := by
      rw [PowerSeries.subst_mul hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs, hS30u]
      calc W ^ 2 * U ^ 8 * (t * (1 + 3 * u) ^ 2)
          = W ^ 2 * U ^ 5 * (U ^ 3 * t) * (1 + 3 * u) ^ 2 := by ring
        _ = W ^ 2 * U ^ 5 * u * (1 + 3 * u) ^ 2 := by rw [hUt]
    have hpoly : ((secondSubdiagNumerPoly : Polynomial ℤ) : PowerSeries ℤ) =
        1 + 2 * u + 9 * u ^ 2 + 73 * u ^ 3 + 41 * u ^ 4 - 189 * u ^ 5 +
          79 * u ^ 6 + 52 * u ^ 7 + 12 * u ^ 8 := by
      have hnc : ∀ k : ℕ, ((k : Polynomial ℤ) : PowerSeries ℤ) = k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, Polynomial.coe_add, ih, Polynomial.coe_one, Nat.cast_succ]
      have h2 := hnc 2; have h9 := hnc 9; have h73 := hnc 73; have h41 := hnc 41
      have h189 := hnc 189; have h79 := hnc 79; have h52 := hnc 52; have h12 := hnc 12
      norm_num at h2 h9 h73 h41 h189 h79 h52 h12
      simp [secondSubdiagNumerPoly, u, h2, h9, h73, h41, h189, h79, h52, h12]
    rw [mul_add, mul_sub, mul_sub, ht1, ht2, ht3, ht4, hpoly]
    simp only [U, W]
    ring
  · simp only [secondSubdiagNumerPoly]
    norm_num [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]

/-- Exact initial values `T(3, 0) = 0`, `T(4, 1) = 1`, `T(5, 2) = 7` and exact binomial-sum
closed form for the second subdiagonal `T(n + 3, n)` of OEIS A385910 for every `n >= 3`. -/
theorem oeisA385910_second_subdiag :
    oeisA385910 3 0 = 0 ∧ oeisA385910 4 1 = 1 ∧ oeisA385910 5 2 = 7 ∧
      ∀ n : ℕ, 3 ≤ n →
        oeisA385910 (n + 3) n =
          ∑ j ∈ Finset.range n, ((j + 1 : ℤ) * (2 : ℤ) ^ j) *
            ∑ i ∈ Finset.range 10, secondSubdiagCoeff i *
              (if j + i ≤ n - 1 then (Nat.choose (3 * n - 8) (n - 1 - j - i) : ℤ) else 0) := by
  have inv_sq : (1 - 2 * PowerSeries.X : PowerSeries ℚ) ^ 2 *
      PowerSeries.mk (fun j => ((j + 1 : ℚ) * (2 : ℚ) ^ j)) = 1 := by
    let g1 : PowerSeries ℚ := PowerSeries.mk fun k => (2 : ℚ) ^ k
    have hg1 : (1 - 2 * PowerSeries.X : PowerSeries ℚ) * g1 = 1 := by
      refine PowerSeries.ext fun k => ?_
      rcases k with _ | m
      · simp [g1, PowerSeries.coeff_zero_eq_constantCoeff]
      · have hr : (1 - 2 * PowerSeries.X : PowerSeries ℚ) * g1 =
            g1 - PowerSeries.C 2 * (PowerSeries.X * g1) := by simp only [map_ofNat]; ring
        rw [hr, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ,
          show PowerSeries.coeff (m + 1) (1 : PowerSeries ℚ) = 0 by simp]
        ring
    have hg2 : g1 ^ 2 = PowerSeries.mk fun j => ((j + 1 : ℚ) * (2 : ℚ) ^ j) := by
      refine PowerSeries.ext fun j => ?_
      rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hterm : ∀ k ∈ Finset.range (j + 1),
          PowerSeries.coeff k g1 * PowerSeries.coeff (j - k) g1 = (2 : ℚ) ^ j := by
        intro k hk
        have hle : k ≤ j := by
          have hlt := Finset.mem_range.mp hk
          omega
        simp only [g1, PowerSeries.coeff_mk, ← pow_add, show k + (j - k) = j by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
    rw [← hg2]
    calc (1 - 2 * PowerSeries.X : PowerSeries ℚ) ^ 2 * g1 ^ 2
        = ((1 - 2 * PowerSeries.X) * g1) ^ 2 := by ring
      _ = 1 := by rw [hg1, one_pow]
  have hcancel_w : ∀ {f g : PowerSeries ℚ},
      (1 - 2 * PowerSeries.X) ^ 3 * f = (1 - 2 * PowerSeries.X) ^ 3 * g → f = g := by
    intro f g h
    let g2 : PowerSeries ℚ := PowerSeries.mk fun j => ((j + 1 : ℚ) * (2 : ℚ) ^ j)
    have hinv3 : (1 - 2 * PowerSeries.X : PowerSeries ℚ) ^ 3 *
        (g2 ^ 2 * (1 - 2 * PowerSeries.X)) = 1 := by
      calc (1 - 2 * PowerSeries.X : PowerSeries ℚ) ^ 3 * (g2 ^ 2 * (1 - 2 * PowerSeries.X))
          = ((1 - 2 * PowerSeries.X) ^ 2 * g2) ^ 2 := by ring
        _ = 1 := by rw [inv_sq, one_pow]
    calc f = ((1 - 2 * PowerSeries.X) ^ 3 * (g2 ^ 2 * (1 - 2 * PowerSeries.X))) * f := by
            rw [hinv3, one_mul]
      _ = (g2 ^ 2 * (1 - 2 * PowerSeries.X)) * ((1 - 2 * PowerSeries.X) ^ 3 * f) := by ring
      _ = (g2 ^ 2 * (1 - 2 * PowerSeries.X)) * ((1 - 2 * PowerSeries.X) ^ 3 * g) := by rw [h]
      _ = ((1 - 2 * PowerSeries.X) ^ 3 * (g2 ^ 2 * (1 - 2 * PowerSeries.X))) * g := by ring
      _ = g := by rw [hinv3, one_mul]
  have hcancel_u : ∀ (k : ℕ) {f g : PowerSeries ℚ},
      (1 + PowerSeries.X) ^ k * f = (1 + PowerSeries.X) ^ k * g → f = g := by
    intro k f g h
    let invQ : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) invOneAddX
    have hinv : (1 + PowerSeries.X : PowerSeries ℚ) ^ k * invQ ^ k = 1 := by
      have hi : (1 + PowerSeries.X : PowerSeries ℚ) * invQ = 1 := by
        simpa [invQ] using
          congr_arg (PowerSeries.map (Int.castRingHom ℚ)) one_add_X_mul_invOneAddX
      rw [← mul_pow, hi, one_pow]
    calc f = ((1 + PowerSeries.X) ^ k * invQ ^ k) * f := by rw [hinv, one_mul]
      _ = invQ ^ k * ((1 + PowerSeries.X) ^ k * f) := by ring
      _ = invQ ^ k * ((1 + PowerSeries.X) ^ k * g) := by rw [h]
      _ = ((1 + PowerSeries.X) ^ k * invQ ^ k) * g := by ring
      _ = g := by rw [hinv, one_mul]
  have ht30 : oeisA385910 3 0 = 0 := by simp [oeisA385910_col_zero]
  have ht41 : oeisA385910 4 1 = 1 := by
    have h := oeisA385910_col_one 3 (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hv2 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have hv3 : padicValNat 3 3 = 1 := padicValNat.self (by omega)
    simpa [hv2] using h
  let D2Q : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (oeisA385910DiagSeries 2)
  have hparam := oeisA385910DiagSeries_two_param.1
  have hparamQ : (1 - 2 * PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 7 * D2Q.subst tParamQ =
      PowerSeries.X *
        (∑ i ∈ Finset.range 10,
          PowerSeries.C (secondSubdiagCoeff i : ℚ) * PowerSeries.X ^ i) := by
    have h := congr_arg (PowerSeries.map (Int.castRingHom ℚ)) hparam
    simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, PowerSeries.map_X] at h
    have hms : PowerSeries.map (Int.castRingHom ℚ)
        ((oeisA385910DiagSeries 2).subst ternaryParamSeries) = D2Q.subst tParamQ :=
      PowerSeries.map_subst (h := Int.castRingHom ℚ)
        (hasSubst_of_coeff_zero coeff_zero_ternaryParam) (oeisA385910DiagSeries 2)
    rw [hms] at h
    rw [h, mul_assoc]
    congr 1
    have hpoly : PowerSeries.map (Int.castRingHom ℚ)
        (secondSubdiagNumerPoly : PowerSeries ℤ) =
        1 + 2 * PowerSeries.X + 9 * PowerSeries.X ^ 2 + 73 * PowerSeries.X ^ 3 +
          41 * PowerSeries.X ^ 4 - 189 * PowerSeries.X ^ 5 + 79 * PowerSeries.X ^ 6 +
          52 * PowerSeries.X ^ 7 + 12 * PowerSeries.X ^ 8 := by
      have hnc : ∀ k : ℕ, ((k : Polynomial ℤ) : PowerSeries ℤ) = k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, Polynomial.coe_add, ih, Polynomial.coe_one, Nat.cast_succ]
      have h2 := hnc 2; have h9 := hnc 9; have h73 := hnc 73; have h41 := hnc 41
      have h189 := hnc 189; have h79 := hnc 79; have h52 := hnc 52; have h12 := hnc 12
      norm_num at h2 h9 h73 h41 h189 h79 h52 h12
      simp [secondSubdiagNumerPoly, h2, h9, h73, h41, h189, h79, h52, h12, map_ofNat]
    rw [hpoly]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, secondSubdiagCoeff]
    norm_num [map_neg, map_one, map_ofNat]
    ring
  have ht52 : oeisA385910 5 2 = 7 := by
    have hc2 := congr_arg (PowerSeries.coeff 2) hparam
    have hD2_0 : PowerSeries.coeff 0 (oeisA385910DiagSeries 2) = 0 := by
      simpa [oeisA385910DiagSeries] using ht30
    have hD2_1 : PowerSeries.coeff 1 (oeisA385910DiagSeries 2) = 1 := by
      simpa [oeisA385910DiagSeries] using ht41
    have hD2_2 : PowerSeries.coeff 2 (oeisA385910DiagSeries 2) = oeisA385910 5 2 := by
      simp [oeisA385910DiagSeries]
    have ht0 : PowerSeries.coeff 0 ternaryParamSeries = 0 := coeff_zero_ternaryParam
    have ht1 : PowerSeries.coeff 1 ternaryParamSeries = 1 := by
      have h := congr_arg (PowerSeries.coeff 1) one_add_X_cubed_mul_ternaryParam
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one, ht0, mul_zero, add_zero,
        show PowerSeries.coeff 0 ((1 + PowerSeries.X : PowerSeries ℤ) ^ 3) = 1 by
          simp [PowerSeries.coeff_zero_eq_constantCoeff], one_mul,
        PowerSeries.coeff_X, if_pos rfl] at h
      exact h
    have ht2 : PowerSeries.coeff 2 ternaryParamSeries = -3 := by
      have h := congr_arg (PowerSeries.coeff 2) one_add_X_cubed_mul_ternaryParam
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a ((1 + PowerSeries.X : PowerSeries ℤ) ^ 3) *
          PowerSeries.coeff b ternaryParamSeries),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        show 2 - 0 = 2 by omega, show 2 - 1 = 1 by omega, Nat.sub_self,
        ht0, mul_zero, add_zero, ht1, mul_one,
        show PowerSeries.coeff 0 ((1 + PowerSeries.X : PowerSeries ℤ) ^ 3) = 1 by
          simp [PowerSeries.coeff_zero_eq_constantCoeff], one_mul,
        show PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℤ) ^ 3) = 3 by
          have hr : (1 + PowerSeries.X : PowerSeries ℤ) ^ 3 =
              1 + PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2 +
                PowerSeries.X ^ 3 := by simp only [map_ofNat]; ring
          rw [hr, map_add, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
          simp [PowerSeries.coeff_X_pow],
        PowerSeries.coeff_X, if_neg (by omega)] at h
      omega
    set S := (oeisA385910DiagSeries 2).subst ternaryParamSeries
    have hS0 : PowerSeries.coeff 0 S = 0 := by
      rw [coeff_subst_eq_sum ht0 _ 0 1 (by omega), Finset.sum_range_one, hD2_0, zero_mul]
    have hS1 : PowerSeries.coeff 1 S = 1 := by
      rw [coeff_subst_eq_sum ht0 _ 1 2 (by omega), Finset.sum_range_succ, Finset.sum_range_one,
        hD2_0, zero_mul, zero_add, hD2_1, one_mul, pow_one, ht1]
    have hS2 : PowerSeries.coeff 2 S = oeisA385910 5 2 - 3 := by
      rw [coeff_subst_eq_sum ht0 _ 2 3 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hD2_0, zero_mul, zero_add, hD2_1, one_mul, pow_one, ht2, hD2_2,
        coeff_pow_eq_leading (r := 1) (fun i hi => by
          have hi0 : i = 0 := by omega
          simpa [hi0] using ht0) 2, ht1, one_pow, mul_one]
      ring
    set L := (1 - 2 * PowerSeries.X : PowerSeries ℤ) ^ 3 * (1 + PowerSeries.X) ^ 7
    have hL0 : PowerSeries.coeff 0 L = 1 := by simp [L, PowerSeries.coeff_zero_eq_constantCoeff]
    have hL1 : PowerSeries.coeff 1 L = 1 := by
      have h2p : ((2 : Polynomial ℤ) : PowerSeries ℤ) = 2 := by
        simpa [one_add_one_eq_two] using Polynomial.coe_add (1 : Polynomial ℤ) 1
      have hLp : L = (((1 - 2 * Polynomial.X : Polynomial ℤ) ^ 3 *
          (1 + Polynomial.X) ^ 7 : Polynomial ℤ) : PowerSeries ℤ) := by
        simp [L, h2p]
      have hexp : (1 - 2 * Polynomial.X : Polynomial ℤ) ^ 3 * (1 + Polynomial.X) ^ 7 =
          1 + Polynomial.X + Polynomial.X ^ 2 *
            (-9 - 15 * Polynomial.X + 21 * Polynomial.X ^ 2 + 63 * Polynomial.X ^ 3 +
              21 * Polynomial.X ^ 4 - 69 * Polynomial.X ^ 5 - 90 * Polynomial.X ^ 6 -
              44 * Polynomial.X ^ 7 - 8 * Polynomial.X ^ 8) := by ring
      rw [hLp, hexp, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_one, if_neg (by omega), Polynomial.coeff_X_one,
        Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      omega
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hL0, hL1, hS0, hS1, hS2] at hc2
    have hrhs2 : PowerSeries.coeff 2 (PowerSeries.X * (1 + 3 * PowerSeries.X) *
        (secondSubdiagNumerPoly : PowerSeries ℤ)) = 5 := by
      rw [mul_assoc, PowerSeries.coeff_succ_X_mul]
      have h1 : PowerSeries.coeff 1 ((1 + 3 * PowerSeries.X : PowerSeries ℤ) *
          (secondSubdiagNumerPoly : PowerSeries ℤ)) = 5 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_one]
        have ha0 : PowerSeries.coeff 0 (1 + 3 * PowerSeries.X : PowerSeries ℤ) = 1 := by
          simp [PowerSeries.coeff_zero_eq_constantCoeff]
        have ha1 : PowerSeries.coeff 1 (1 + 3 * PowerSeries.X : PowerSeries ℤ) = 3 := by
          have hr : (1 + 3 * PowerSeries.X : PowerSeries ℤ) =
              1 + PowerSeries.C 3 * PowerSeries.X := by simp [map_ofNat]
          rw [hr, map_add, PowerSeries.coeff_C_mul]
          simp
        have hb0 : PowerSeries.coeff 0 (secondSubdiagNumerPoly : PowerSeries ℤ) = 1 := by
          simp [secondSubdiagNumerPoly]
        have hb1 : PowerSeries.coeff 1 (secondSubdiagNumerPoly : PowerSeries ℤ) = 2 := by
          rw [Polynomial.coeff_coe]
          have hq : secondSubdiagNumerPoly =
              1 + Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 *
                (9 + 73 * Polynomial.X + 41 * Polynomial.X ^ 2 - 189 * Polynomial.X ^ 3 +
                  79 * Polynomial.X ^ 4 + 52 * Polynomial.X ^ 5 + 12 * Polynomial.X ^ 6) := by
            simp only [secondSubdiagNumerPoly]
            rw [show Polynomial.C (2 : ℤ) = 2 from map_ofNat Polynomial.C 2]
            ring
          rw [hq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
            if_neg (by omega), Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            Polynomial.coeff_X_pow_mul', if_neg (by omega)]
          omega
        rw [ha0, ha1, hb0, hb1]
        norm_num
      exact h1
    rw [hrhs2] at hc2
    omega
  refine ⟨ht30, ht41, ht52, fun n hn => ?_⟩
  have hV0 : PowerSeries.coeff 0 vParamQ = 1 := by
    simp [vParamQ, PowerSeries.coeff_zero_eq_constantCoeff]
  have hlag := coeff_eq_lagrange hV0 tParamQ_mul_vParamQ D2Q n
  let g2 : PowerSeries ℚ := PowerSeries.mk fun j => ((j + 1 : ℚ) * (2 : ℚ) ^ j)
  let C9 : PowerSeries ℚ :=
    ∑ i ∈ Finset.range 10, PowerSeries.C (secondSubdiagCoeff i : ℚ) * PowerSeries.X ^ i
  have hprod : D2Q.subst tParamQ * PowerSeries.derivative ℚ tParamQ * vParamQ ^ (n + 1) =
      PowerSeries.X * (g2 * (C9 * (1 + PowerSeries.X) ^ (3 * n - 8))) := by
    apply hcancel_w
    apply hcancel_u 5
    have hv : vParamQ ^ (n + 1) = vParamQ ^ 2 * (1 + PowerSeries.X) ^ (3 * (n - 1)) := by
      unfold vParamQ
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    have hexp : (1 + PowerSeries.X : PowerSeries ℚ) ^ 7 *
        (1 + PowerSeries.X) ^ (3 * (n - 1)) =
        (1 + PowerSeries.X) ^ 12 * (1 + PowerSeries.X) ^ (3 * n - 8) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc (1 + PowerSeries.X) ^ 5 * ((1 - 2 * PowerSeries.X) ^ 3 *
            (D2Q.subst tParamQ * PowerSeries.derivative ℚ tParamQ * vParamQ ^ (n + 1)))
        = (1 + PowerSeries.X) ^ 5 * ((1 - 2 * PowerSeries.X) ^ 3 *
            (D2Q.subst tParamQ * (PowerSeries.derivative ℚ tParamQ * vParamQ ^ 2) *
              (1 + PowerSeries.X) ^ (3 * (n - 1)))) := by rw [hv]; ring
      _ = (1 - 2 * PowerSeries.X) ^ 4 * D2Q.subst tParamQ *
            ((1 + PowerSeries.X) ^ 7 * (1 + PowerSeries.X) ^ (3 * (n - 1))) := by
            rw [deriv_tParamQ_mul_vParamQ_sq]; ring
      _ = ((1 - 2 * PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 7 * D2Q.subst tParamQ) *
            (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) ^ 5 *
            (1 + PowerSeries.X) ^ (3 * n - 8) := by rw [hexp]; ring
      _ = ((1 - 2 * PowerSeries.X) ^ 2 * g2) * ((1 + PowerSeries.X) ^ 5 *
            ((1 - 2 * PowerSeries.X) * (PowerSeries.X * C9 *
              (1 + PowerSeries.X) ^ (3 * n - 8)))) := by rw [hparamQ, inv_sq]; ring
      _ = (1 + PowerSeries.X) ^ 5 * ((1 - 2 * PowerSeries.X) ^ 3 *
            (PowerSeries.X * (g2 * (C9 * (1 + PowerSeries.X) ^ (3 * n - 8))))) := by ring
  rw [hprod] at hlag
  have hD2c : PowerSeries.coeff n D2Q = (oeisA385910 (n + 3) n : ℚ) := by
    simp [D2Q, oeisA385910DiagSeries, show n + 1 + 2 = n + 3 by omega]
  rw [hD2c] at hlag
  have hn_eq : n = (n - 1) + 1 := by omega
  have hlag_rhs : PowerSeries.coeff n
      (PowerSeries.X * (g2 * (C9 * (1 + PowerSeries.X) ^ (3 * n - 8)))) =
      ∑ j ∈ Finset.range n, PowerSeries.coeff j g2 *
        PowerSeries.coeff (n - 1 - j) (C9 * (1 + PowerSeries.X) ^ (3 * n - 8)) := by
    set R := C9 * (1 + PowerSeries.X) ^ (3 * n - 8)
    conv_lhs => rw [hn_eq, PowerSeries.coeff_succ_X_mul]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => PowerSeries.coeff j g2 * PowerSeries.coeff k R),
      show (n - 1).succ = n by omega]
  rw [hlag_rhs] at hlag
  have hsum : (∑ j ∈ Finset.range n, PowerSeries.coeff j g2 *
      PowerSeries.coeff (n - 1 - j) (C9 * (1 + PowerSeries.X) ^ (3 * n - 8))) =
      ∑ j ∈ Finset.range n, (((j + 1 : ℤ) * (2 : ℤ) ^ j : ℤ) : ℚ) *
        ∑ i ∈ Finset.range 10, (secondSubdiagCoeff i : ℚ) *
          (if j + i ≤ n - 1 then (Nat.choose (3 * n - 8) (n - 1 - j - i) : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n - 1 := by
      have hlt := Finset.mem_range.mp hj
      omega
    congr 1
    · simp [g2]
    · simp only [C9, Finset.sum_mul, mul_assoc, map_sum, PowerSeries.coeff_C_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [coeff_X_pow_mul_gen]
      by_cases hij : j + i ≤ n - 1
      · rw [if_pos (by omega), if_pos hij, coeff_one_add_X_pow_Q]
      · rw [if_neg (by omega), if_neg hij]
  rw [hsum] at hlag
  have hq : (oeisA385910 (n + 3) n : ℚ) =
      ((∑ j ∈ Finset.range n, ((j + 1 : ℤ) * (2 : ℤ) ^ j) *
        ∑ i ∈ Finset.range 10, secondSubdiagCoeff i *
          (if j + i ≤ n - 1 then
            (Nat.choose (3 * n - 8) (n - 1 - j - i) : ℤ) else 0) : ℤ) : ℚ) := by
    rw [hlag]
    push_cast
    rfl
  exact_mod_cast hq

private def IsRatParam (d : ℕ) (f : PowerSeries ℤ) : Prop :=
  ∃ (e : ℕ) (P : Polynomial ℤ),
    (1 + PowerSeries.X) ^ e * (1 - 2 * PowerSeries.X) ^ d * f = (P : PowerSeries ℤ)

private theorem isRatParam_zero (d : ℕ) : IsRatParam d 0 :=
  ⟨0, 0, by simp⟩

private theorem isRatParam_mono {d1 d2 : ℕ} (hd : d1 ≤ d2) {f : PowerSeries ℤ}
    (hf : IsRatParam d1 f) : IsRatParam d2 f := by
  rcases hf with ⟨e, P, hP⟩
  refine ⟨e, (1 - 2 * Polynomial.X) ^ (d2 - d1) * P, ?_⟩
  have hsplit : (1 - 2 * PowerSeries.X : PowerSeries ℤ) ^ d2 =
      (1 - 2 * PowerSeries.X) ^ (d2 - d1) * (1 - 2 * PowerSeries.X) ^ d1 := by
    rw [← pow_add]
    congr 1
    omega
  have h2p : ((2 : Polynomial ℤ) : PowerSeries ℤ) = 2 := by
    simpa [one_add_one_eq_two] using Polynomial.coe_add (1 : Polynomial ℤ) 1
  have hcoe : (((1 - 2 * Polynomial.X) ^ (d2 - d1) * P : Polynomial ℤ) : PowerSeries ℤ) =
      (1 - 2 * PowerSeries.X) ^ (d2 - d1) * (P : PowerSeries ℤ) := by
    simp [h2p]
  rw [hcoe, ← hP, hsplit]
  ring

private theorem isRatParam_add {d : ℕ} {f g : PowerSeries ℤ}
    (hf : IsRatParam d f) (hg : IsRatParam d g) : IsRatParam d (f + g) := by
  rcases hf with ⟨e1, P1, hP1⟩
  rcases hg with ⟨e2, P2, hP2⟩
  refine ⟨e1 + e2, (1 + Polynomial.X) ^ e2 * P1 + (1 + Polynomial.X) ^ e1 * P2, ?_⟩
  have hcoe : (((1 + Polynomial.X) ^ e2 * P1 + (1 + Polynomial.X) ^ e1 * P2 : Polynomial ℤ) :
      PowerSeries ℤ) =
      (1 + PowerSeries.X) ^ e2 * (P1 : PowerSeries ℤ) +
        (1 + PowerSeries.X) ^ e1 * (P2 : PowerSeries ℤ) := by simp
  rw [hcoe, ← hP1, ← hP2, pow_add]
  ring

private theorem isRatParam_sub {d : ℕ} {f g : PowerSeries ℤ}
    (hf : IsRatParam d f) (hg : IsRatParam d g) : IsRatParam d (f - g) := by
  rcases hf with ⟨e1, P1, hP1⟩
  rcases hg with ⟨e2, P2, hP2⟩
  refine ⟨e1 + e2, (1 + Polynomial.X) ^ e2 * P1 - (1 + Polynomial.X) ^ e1 * P2, ?_⟩
  have hcoe : (((1 + Polynomial.X) ^ e2 * P1 - (1 + Polynomial.X) ^ e1 * P2 : Polynomial ℤ) :
      PowerSeries ℤ) =
      (1 + PowerSeries.X) ^ e2 * (P1 : PowerSeries ℤ) -
        (1 + PowerSeries.X) ^ e1 * (P2 : PowerSeries ℤ) := by simp
  rw [hcoe, ← hP1, ← hP2, pow_add]
  ring

private theorem isRatParam_mul {d1 d2 : ℕ} {f g : PowerSeries ℤ}
    (hf : IsRatParam d1 f) (hg : IsRatParam d2 g) : IsRatParam (d1 + d2) (f * g) := by
  rcases hf with ⟨e1, P1, hP1⟩
  rcases hg with ⟨e2, P2, hP2⟩
  refine ⟨e1 + e2, P1 * P2, ?_⟩
  have hcoe : ((P1 * P2 : Polynomial ℤ) : PowerSeries ℤ) =
      (P1 : PowerSeries ℤ) * (P2 : PowerSeries ℤ) := by simp
  rw [hcoe, ← hP1, ← hP2, pow_add, pow_add]
  ring

private theorem isRatParam_sum {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, IsRatParam d (f i)) : IsRatParam d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRatParam_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRatParam_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isRatParam_const (c : ℤ) : IsRatParam 0 (PowerSeries.C c) :=
  ⟨0, Polynomial.C c, by rw [pow_zero, pow_zero, mul_one, one_mul, Polynomial.coe_C]⟩

private theorem isRatParam_tParam : IsRatParam 0 ternaryParamSeries :=
  ⟨3, Polynomial.X, by simpa using one_add_X_cubed_mul_ternaryParam⟩

private theorem isRatParam_tParam_pow : ∀ a : ℕ, IsRatParam 0 (ternaryParamSeries ^ a)
  | 0 => ⟨0, 1, by simp⟩
  | a + 1 => by
      rw [pow_succ]
      simpa using isRatParam_mul (isRatParam_tParam_pow a) isRatParam_tParam

private def diagPole (r : ℕ) : ℕ :=
  if r = 0 then 0 else 2 * r - 1

private theorem diagPole_add_le (a b : ℕ) : diagPole a + diagPole b ≤ diagPole (a + b) := by
  unfold diagPole
  split_ifs <;> omega

private theorem isRatParam_biv_mul {M : ℕ} {H K : PowerSeries (PowerSeries ℤ)}
    (hH : ∀ r ≤ M, IsRatParam (diagPole r) ((PowerSeries.coeff r H).subst ternaryParamSeries))
    (hK : ∀ r ≤ M, IsRatParam (diagPole r) ((PowerSeries.coeff r K).subst ternaryParamSeries)) :
    ∀ r ≤ M, IsRatParam (diagPole r) ((PowerSeries.coeff r (H * K)).subst ternaryParamSeries) := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  intro r hr
  have hsum : (∑ p ∈ Finset.antidiagonal r,
      PowerSeries.coeff p.1 H * PowerSeries.coeff p.2 K).subst ternaryParamSeries =
      ∑ p ∈ Finset.antidiagonal r,
        (PowerSeries.coeff p.1 H * PowerSeries.coeff p.2 K).subst ternaryParamSeries := by
    simpa only [PowerSeries.coe_substAlgHom] using
      map_sum (PowerSeries.substAlgHom hs)
        (fun p : ℕ × ℕ => PowerSeries.coeff p.1 H * PowerSeries.coeff p.2 K)
        (Finset.antidiagonal r)
  rw [PowerSeries.coeff_mul, hsum]
  refine isRatParam_sum _ _ fun p hp => ?_
  have hsum : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
  rw [PowerSeries.subst_mul hs]
  exact isRatParam_mono (by rw [← hsum]; exact diagPole_add_le p.1 p.2)
    (isRatParam_mul (hH p.1 (by omega)) (hK p.2 (by omega)))

private theorem isRatParam_biv_pow {M : ℕ} {H : PowerSeries (PowerSeries ℤ)}
    (hH : ∀ r ≤ M, IsRatParam (diagPole r) ((PowerSeries.coeff r H).subst ternaryParamSeries)) :
    ∀ d : ℕ, ∀ r ≤ M,
      IsRatParam (diagPole r) ((PowerSeries.coeff r (H ^ d)).subst ternaryParamSeries)
  | 0, r, _ => by
      rcases r with _ | r'
      · refine ⟨0, 1, ?_⟩
        have h1 : (1 : PowerSeries ℤ).subst ternaryParamSeries = 1 := by
          simpa using PowerSeries.subst_C (S := ℤ) (a := ternaryParamSeries) (1 : ℤ)
        simp [diagPole, h1]
      · have h0 : (0 : PowerSeries ℤ).subst ternaryParamSeries = 0 := by
          simpa using PowerSeries.subst_C (S := ℤ) (a := ternaryParamSeries) (0 : ℤ)
        simpa [h0] using isRatParam_zero (diagPole (r' + 1))
  | d + 1, r, hr => by
      rw [pow_succ]
      exact isRatParam_biv_mul (isRatParam_biv_pow hH d) hH r hr

private theorem isRatParam_C_mul_tParam_pow (c : ℤ) (a : ℕ) :
    IsRatParam 0 (PowerSeries.C c * ternaryParamSeries ^ a) :=
  ⟨3 * a, Polynomial.C c * Polynomial.X ^ a, by
    rw [pow_zero, mul_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X]
    calc (1 + PowerSeries.X) ^ (3 * a) * (PowerSeries.C c * ternaryParamSeries ^ a)
        = PowerSeries.C c * (((1 + PowerSeries.X) ^ 3 * ternaryParamSeries) ^ a) := by
            rw [mul_pow, ← pow_mul]; ring
      _ = PowerSeries.C c * PowerSeries.X ^ a := by rw [one_add_X_cubed_mul_ternaryParam]⟩

private theorem isRatParam_C_mul_tParam_mul {d : ℕ} (c : ℤ) {g : PowerSeries ℤ}
    (hg : IsRatParam d g) :
    IsRatParam d (PowerSeries.C c * ternaryParamSeries * g) := by
  have h0 : IsRatParam 0 (PowerSeries.C c * ternaryParamSeries) := by
    simpa only [pow_one] using isRatParam_C_mul_tParam_pow c 1
  have h := isRatParam_mul h0 hg
  rwa [zero_add] at h

private theorem isRatParam_C_mul_tParam_pow_mul {d : ℕ} (c : ℤ) (a : ℕ) {g : PowerSeries ℤ}
    (hg : IsRatParam d g) :
    IsRatParam d (PowerSeries.C c * ternaryParamSeries ^ a * g) := by
  have h := isRatParam_mul (isRatParam_C_mul_tParam_pow c a) hg
  rwa [zero_add] at h

private theorem subst_tParam_sum {α : Type} (s : Finset α) (g : α → PowerSeries ℤ) :
    (∑ i ∈ s, g i).subst ternaryParamSeries = ∑ i ∈ s, (g i).subst ternaryParamSeries := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  simpa only [PowerSeries.coe_substAlgHom] using map_sum (PowerSeries.substAlgHom hs) g s

private theorem subst_tParam_C (c : ℤ) :
    (PowerSeries.C c : PowerSeries ℤ).subst ternaryParamSeries = PowerSeries.C c := by
  simpa using PowerSeries.subst_C (S := ℤ) (a := ternaryParamSeries) c

private theorem subst_tParam_one : (1 : PowerSeries ℤ).subst ternaryParamSeries = 1 := by
  simpa using subst_tParam_C 1

private theorem subst_tParam_zero : (0 : PowerSeries ℤ).subst ternaryParamSeries = 0 := by
  simpa using subst_tParam_C 0

private theorem isRatParam_s2Biv {M : ℕ}
    (hB : ∀ r ≤ M, IsRatParam (diagPole r) ((PowerSeries.coeff r diagBiv).subst ternaryParamSeries))
    (r : ℕ) (hr : r ≤ M) :
    IsRatParam (diagPole r) ((PowerSeries.coeff r s2Biv).subst ternaryParamSeries) := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  have hrew : (2 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 2 =
      PowerSeries.C (PowerSeries.C 2 * PowerSeries.X) * diagBiv ^ 2 := by
    simp [map_mul, map_ofNat]
  rw [s2Biv, hrew, map_add, PowerSeries.subst_add hs, PowerSeries.coeff_C_mul,
    PowerSeries.subst_mul hs, PowerSeries.subst_mul hs, subst_tParam_C 2, PowerSeries.subst_X hs]
  refine isRatParam_add ?_ ?_
  · rcases r with _ | r'
    · exact ⟨0, 1, by simp [diagPole, subst_tParam_one]⟩
    · simpa [subst_tParam_zero] using isRatParam_zero (diagPole (r' + 1))
  · exact isRatParam_C_mul_tParam_mul 2 (isRatParam_biv_pow hB 2 r hr)

private theorem isRatParam_s3Biv {M : ℕ}
    (hB : ∀ r ≤ M, IsRatParam (diagPole r) ((PowerSeries.coeff r diagBiv).subst ternaryParamSeries))
    (r : ℕ) (hr : r ≤ M) :
    IsRatParam (diagPole r) ((PowerSeries.coeff r s3Biv).subst ternaryParamSeries) := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  have hrew : (3 : PowerSeries (PowerSeries ℤ)) * PowerSeries.C PowerSeries.X * diagBiv ^ 3 =
      PowerSeries.C (PowerSeries.C 3 * PowerSeries.X) * diagBiv ^ 3 := by
    simp [map_mul, map_ofNat]
  rw [s3Biv, hrew, map_add, PowerSeries.subst_add hs, PowerSeries.coeff_C_mul,
    PowerSeries.subst_mul hs, PowerSeries.subst_mul hs, subst_tParam_C 3, PowerSeries.subst_X hs]
  refine isRatParam_add ?_ ?_
  · rcases r with _ | r'
    · exact ⟨0, 1, by simp [diagPole, subst_tParam_one]⟩
    · simpa [subst_tParam_zero] using isRatParam_zero (diagPole (r' + 1))
  · exact isRatParam_C_mul_tParam_mul 3 (isRatParam_biv_pow hB 3 r hr)

private theorem isRatParam_cube_rem {M : ℕ} (hM : 2 ≤ M)
    (ih : ∀ r < M,
      IsRatParam (diagPole r) ((oeisA385910DiagSeries r).subst ternaryParamSeries)) :
    IsRatParam (2 * M - 2)
      ((PowerSeries.coeff M (diagBiv ^ 3) -
        3 * oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M).subst
          ternaryParamSeries) := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  have hexp : PowerSeries.coeff M (diagBiv ^ 3) -
      3 * oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M =
      ∑ p ∈ Finset.antidiagonal M, ∑ q ∈ Finset.antidiagonal p.1,
        if q.1 < M ∧ q.2 < M ∧ p.2 < M then
          oeisA385910DiagSeries q.1 * oeisA385910DiagSeries q.2 * oeisA385910DiagSeries p.2
        else 0 := by
    rw [pow_succ diagBiv 2, sq, PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_mul, Finset.sum_mul, diagBiv, PowerSeries.coeff_mk]
    have hsplit : ∀ p ∈ Finset.antidiagonal M, ∀ q ∈ Finset.antidiagonal p.1,
        oeisA385910DiagSeries q.1 * oeisA385910DiagSeries q.2 * oeisA385910DiagSeries p.2 =
        (if q.1 < M ∧ q.2 < M ∧ p.2 < M then
          oeisA385910DiagSeries q.1 * oeisA385910DiagSeries q.2 * oeisA385910DiagSeries p.2
        else 0) +
        (if ¬ (q.1 < M ∧ q.2 < M ∧ p.2 < M) then
          oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M
        else 0) := by
      intro p hp q hq
      have hps : p.1 + p.2 = M := Finset.mem_antidiagonal.mp hp
      have hqs : q.1 + q.2 = p.1 := Finset.mem_antidiagonal.mp hq
      by_cases hc : q.1 < M ∧ q.2 < M ∧ p.2 < M
      · simp [hc]
      · rw [if_neg hc, zero_add, if_pos hc]
        by_cases h1 : M ≤ q.1
        · rw [show q.1 = M by omega, show q.2 = 0 by omega, show p.2 = 0 by omega]; ring
        · by_cases h2 : M ≤ q.2
          · rw [show q.1 = 0 by omega, show q.2 = M by omega, show p.2 = 0 by omega]; ring
          · rw [show q.1 = 0 by omega, show q.2 = 0 by omega, show p.2 = M by omega]; ring
    have hcongr : (∑ p ∈ Finset.antidiagonal M, ∑ q ∈ Finset.antidiagonal p.1,
        oeisA385910DiagSeries q.1 * oeisA385910DiagSeries q.2 * oeisA385910DiagSeries p.2) =
        (∑ p ∈ Finset.antidiagonal M, ∑ q ∈ Finset.antidiagonal p.1,
          if q.1 < M ∧ q.2 < M ∧ p.2 < M then
            oeisA385910DiagSeries q.1 * oeisA385910DiagSeries q.2 * oeisA385910DiagSeries p.2
          else 0) +
        (∑ p ∈ Finset.antidiagonal M, ∑ q ∈ Finset.antidiagonal p.1,
          if ¬ (q.1 < M ∧ q.2 < M ∧ p.2 < M) then
            oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M
          else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hsplit p hp q hq
    have h3terms : (∑ p ∈ Finset.antidiagonal M, ∑ q ∈ Finset.antidiagonal p.1,
        if ¬ (q.1 < M ∧ q.2 < M ∧ p.2 < M) then
          oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M
        else 0) = 3 * oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M := by
      rw [Finset.sum_sigma']
      let s3 : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
        {⟨(M, 0), (M, 0)⟩, ⟨(M, 0), (0, M)⟩, ⟨(0, M), (0, 0)⟩}
      have hsub : s3 ⊆ (Finset.antidiagonal M).sigma (fun p => Finset.antidiagonal p.1) := by
        intro x hx
        simp only [s3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [Finset.mem_sigma, Finset.mem_antidiagonal]
      rw [← Finset.sum_subset hsub]
      · have hne12 : (⟨(M, 0), (M, 0)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ) ≠ ⟨(M, 0), (0, M)⟩ := fun h => by
          have := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).1; omega
        have hne13 : (⟨(M, 0), (M, 0)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ) ≠ ⟨(0, M), (0, 0)⟩ := fun h => by
          have := (Prod.mk.inj (Sigma.mk.inj h).1).1; omega
        have hne23 : (⟨(M, 0), (0, M)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ) ≠ ⟨(0, M), (0, 0)⟩ := fun h => by
          have := (Prod.mk.inj (Sigma.mk.inj h).1).1; omega
        have hnot1 : (⟨(M, 0), (M, 0)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ) ∉
            ({⟨(M, 0), (0, M)⟩, ⟨(0, M), (0, 0)⟩} : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ)) := by
          simp [hne12, hne13]
        have hnot2 : (⟨(M, 0), (0, M)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ) ∉
            ({⟨(0, M), (0, 0)⟩} : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ)) := by simp [hne23]
        let x1 : Σ _ : ℕ × ℕ, ℕ × ℕ := ⟨(M, 0), (M, 0)⟩
        let x2 : Σ _ : ℕ × ℕ, ℕ × ℕ := ⟨(M, 0), (0, M)⟩
        let x3 : Σ _ : ℕ × ℕ, ℕ × ℕ := ⟨(0, M), (0, 0)⟩
        change (∑ x ∈ insert x1 (insert x2 ({x3} : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ))), _) = _
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
          if_pos (by dsimp; omega), if_pos (by dsimp; omega), if_pos (by dsimp; omega)]
        ring
      · intro x hx hnot
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
        rw [if_neg]
        intro hbad
        apply hnot
        rcases x with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
        simp only [s3, Finset.mem_insert, Finset.mem_singleton, Sigma.mk.injEq,
          Prod.mk.injEq, heq_eq_eq] at hx hbad ⊢
        omega
    rw [hcongr, h3terms, add_sub_cancel_right]
  rw [hexp, subst_tParam_sum]
  refine isRatParam_sum _ _ fun p hp => ?_
  have hps : p.1 + p.2 = M := Finset.mem_antidiagonal.mp hp
  rw [subst_tParam_sum]
  refine isRatParam_sum _ _ fun q hq => ?_
  have hqs : q.1 + q.2 = p.1 := Finset.mem_antidiagonal.mp hq
  by_cases hc : q.1 < M ∧ q.2 < M ∧ p.2 < M
  · rw [if_pos hc, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs]
    have hpole : diagPole q.1 + diagPole q.2 + diagPole p.2 ≤ 2 * M - 2 := by
      unfold diagPole; split_ifs <;> omega
    exact isRatParam_mono hpole
      (isRatParam_mul (isRatParam_mul (ih q.1 hc.1) (ih q.2 hc.2.1)) (ih p.2 hc.2.2))
  · rw [if_neg hc, subst_tParam_zero]
    exact isRatParam_zero (2 * M - 2)

private theorem isRatParam_lhs_higher {M : ℕ} (hM : 2 ≤ M)
    (hB : ∀ r ≤ M - 1,
      IsRatParam (diagPole r) ((PowerSeries.coeff r diagBiv).subst ternaryParamSeries))
    (hS2 : ∀ r ≤ M - 1,
      IsRatParam (diagPole r) ((PowerSeries.coeff r s2Biv).subst ternaryParamSeries)) :
    IsRatParam (2 * M - 2)
      ((PowerSeries.coeff M (diagBiv * diagSubstTrunc 2 M s2Biv) -
        PowerSeries.coeff M (diagBiv * s2Biv)).subst ternaryParamSeries) := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  have ht10 : oeisA385910 1 0 = 1 := by simp [oeisA385910_col_zero]
  have hsplit : PowerSeries.coeff M (diagBiv * diagSubstTrunc 2 M s2Biv) -
      PowerSeries.coeff M (diagBiv * s2Biv) =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        if (a ≠ 0 ∨ b ≠ 0) ∧ a + 2 * b ≤ M then
          PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a *
            PowerSeries.coeff (M - (a + 2 * b)) (diagBiv * s2Biv ^ (a + 1 + b))
        else 0 := by
    unfold diagSubstTrunc
    simp only [show 2 - 1 = 1 by omega, one_mul, Finset.mul_sum, map_sum]
    have hterm : ∀ a ∈ Finset.range (M + 1), ∀ b ∈ Finset.range (M + 1),
        PowerSeries.coeff M (diagBiv *
          (if a + 2 * b ≤ M then
            PowerSeries.C (PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a) *
              (PowerSeries.X ^ (a + 2 * b) * s2Biv ^ (a + 1 + b))
          else 0)) =
        (if a = 0 ∧ b = 0 then PowerSeries.coeff M (diagBiv * s2Biv) else 0) +
        (if (a ≠ 0 ∨ b ≠ 0) ∧ a + 2 * b ≤ M then
          PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a *
            PowerSeries.coeff (M - (a + 2 * b)) (diagBiv * s2Biv ^ (a + 1 + b))
        else 0) := by
      intro a _ b _
      by_cases h00 : a = 0 ∧ b = 0
      · rcases h00 with ⟨rfl, rfl⟩; simp [ht10]
      · have hne : a ≠ 0 ∨ b ≠ 0 := by omega
        rw [if_neg h00, zero_add]
        by_cases hle : a + 2 * b ≤ M
        · rw [if_pos hle, if_pos ⟨hne, hle⟩]
          have hr : diagBiv * (PowerSeries.C (PowerSeries.C (oeisA385910 (a + 1 + b) a) *
              PowerSeries.X ^ a) * (PowerSeries.X ^ (a + 2 * b) * s2Biv ^ (a + 1 + b))) =
              PowerSeries.C (PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a) *
                (PowerSeries.X ^ (a + 2 * b) * (diagBiv * s2Biv ^ (a + 1 + b))) := by ring
          rw [hr, PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen, if_pos hle]
        · simp [hle]
    have hc : (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        PowerSeries.coeff M (diagBiv *
          (if a + 2 * b ≤ M then
            PowerSeries.C (PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a) *
              (PowerSeries.X ^ (a + 2 * b) * s2Biv ^ (a + 1 + b))
          else 0))) =
        PowerSeries.coeff M (diagBiv * s2Biv) +
        ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          if (a ≠ 0 ∨ b ≠ 0) ∧ a + 2 * b ≤ M then
            PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a *
              PowerSeries.coeff (M - (a + 2 * b)) (diagBiv * s2Biv ^ (a + 1 + b))
          else 0 := by
      trans ((∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          if a = 0 ∧ b = 0 then PowerSeries.coeff M (diagBiv * s2Biv) else 0) +
        ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          if (a ≠ 0 ∨ b ≠ 0) ∧ a + 2 * b ≤ M then
            PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a *
              PowerSeries.coeff (M - (a + 2 * b)) (diagBiv * s2Biv ^ (a + 1 + b))
          else 0)
      · simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb
      · congr 1
        have hinner : ∀ a ∈ Finset.range (M + 1),
            (∑ b ∈ Finset.range (M + 1),
              if a = 0 ∧ b = 0 then PowerSeries.coeff M (diagBiv * s2Biv) else 0) =
            if a = 0 then PowerSeries.coeff M (diagBiv * s2Biv) else 0 := by
          intro a _; by_cases ha0 : a = 0 <;> simp [ha0]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
          if_pos (Finset.mem_range.mpr (by omega))]
    rw [hc, add_sub_cancel_left]
  rw [hsplit, subst_tParam_sum]
  refine isRatParam_sum _ _ fun a _ => ?_
  rw [subst_tParam_sum]
  refine isRatParam_sum _ _ fun b _ => ?_
  by_cases hc : (a ≠ 0 ∨ b ≠ 0) ∧ a + 2 * b ≤ M
  · rw [if_pos hc, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs,
      subst_tParam_C, PowerSeries.subst_pow hs, PowerSeries.subst_X hs]
    have hrle : M - (a + 2 * b) ≤ M - 1 := by omega
    have hpole : diagPole (M - (a + 2 * b)) ≤ 2 * M - 2 := by
      unfold diagPole; split_ifs <;> omega
    refine isRatParam_mono hpole ?_
    exact isRatParam_C_mul_tParam_pow_mul (oeisA385910 (a + 1 + b) a) a
      (isRatParam_biv_mul hB (isRatParam_biv_pow hS2 (a + 1 + b)) _ hrle)
  · rw [if_neg hc, subst_tParam_zero]
    exact isRatParam_zero (2 * M - 2)

private theorem isRatParam_rhs_higher {M : ℕ} (hM : 2 ≤ M)
    (hS3 : ∀ r ≤ M - 1,
      IsRatParam (diagPole r) ((PowerSeries.coeff r s3Biv).subst ternaryParamSeries)) :
    IsRatParam (2 * M - 2)
      ((PowerSeries.coeff M (diagSubstTrunc 3 M s3Biv) -
        PowerSeries.coeff M s3Biv).subst ternaryParamSeries) := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  have ht10 : oeisA385910 1 0 = 1 := by simp [oeisA385910_col_zero]
  have hsplit : PowerSeries.coeff M (diagSubstTrunc 3 M s3Biv) -
      PowerSeries.coeff M s3Biv =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        if (a ≠ 0 ∨ b ≠ 0) ∧ 2 * a + 3 * b ≤ M then
          PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a *
            PowerSeries.coeff (M - (2 * a + 3 * b)) (s3Biv ^ (a + 1 + b))
        else 0 := by
    unfold diagSubstTrunc
    simp only [show 3 - 1 = 2 by omega, map_sum]
    have hterm : ∀ a ∈ Finset.range (M + 1), ∀ b ∈ Finset.range (M + 1),
        PowerSeries.coeff M (if 2 * a + 3 * b ≤ M then
          PowerSeries.C (PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a) *
            (PowerSeries.X ^ (2 * a + 3 * b) * s3Biv ^ (a + 1 + b))
        else 0) =
        (if a = 0 ∧ b = 0 then PowerSeries.coeff M s3Biv else 0) +
        (if (a ≠ 0 ∨ b ≠ 0) ∧ 2 * a + 3 * b ≤ M then
          PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a *
            PowerSeries.coeff (M - (2 * a + 3 * b)) (s3Biv ^ (a + 1 + b))
        else 0) := by
      intro a _ b _
      by_cases h00 : a = 0 ∧ b = 0
      · rcases h00 with ⟨rfl, rfl⟩; simp [ht10]
      · have hne : a ≠ 0 ∨ b ≠ 0 := by omega
        rw [if_neg h00, zero_add]
        by_cases hle : 2 * a + 3 * b ≤ M
        · rw [if_pos hle, if_pos ⟨hne, hle⟩, PowerSeries.coeff_C_mul, coeff_X_pow_mul_gen,
            if_pos hle]
        · simp [hle]
    have hc : (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        PowerSeries.coeff M (if 2 * a + 3 * b ≤ M then
          PowerSeries.C (PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a) *
            (PowerSeries.X ^ (2 * a + 3 * b) * s3Biv ^ (a + 1 + b))
        else 0)) =
        PowerSeries.coeff M s3Biv +
        ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          if (a ≠ 0 ∨ b ≠ 0) ∧ 2 * a + 3 * b ≤ M then
            PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a *
              PowerSeries.coeff (M - (2 * a + 3 * b)) (s3Biv ^ (a + 1 + b))
          else 0 := by
      trans ((∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          if a = 0 ∧ b = 0 then PowerSeries.coeff M s3Biv else 0) +
        ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          if (a ≠ 0 ∨ b ≠ 0) ∧ 2 * a + 3 * b ≤ M then
            PowerSeries.C (oeisA385910 (a + 1 + b) a) * PowerSeries.X ^ a *
              PowerSeries.coeff (M - (2 * a + 3 * b)) (s3Biv ^ (a + 1 + b))
          else 0)
      · simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb
      · congr 1
        have hinner : ∀ a ∈ Finset.range (M + 1),
            (∑ b ∈ Finset.range (M + 1),
              if a = 0 ∧ b = 0 then PowerSeries.coeff M s3Biv else 0) =
            if a = 0 then PowerSeries.coeff M s3Biv else 0 := by
          intro a _; by_cases ha0 : a = 0 <;> simp [ha0]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
          if_pos (Finset.mem_range.mpr (by omega))]
    rw [hc, add_sub_cancel_left]
  rw [hsplit, subst_tParam_sum]
  refine isRatParam_sum _ _ fun a _ => ?_
  rw [subst_tParam_sum]
  refine isRatParam_sum _ _ fun b _ => ?_
  by_cases hc : (a ≠ 0 ∨ b ≠ 0) ∧ 2 * a + 3 * b ≤ M
  · rw [if_pos hc, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs,
      subst_tParam_C, PowerSeries.subst_pow hs, PowerSeries.subst_X hs]
    have hrle : M - (2 * a + 3 * b) ≤ M - 1 := by omega
    have hpole : diagPole (M - (2 * a + 3 * b)) ≤ 2 * M - 2 := by
      unfold diagPole; split_ifs <;> omega
    refine isRatParam_mono hpole ?_
    exact isRatParam_C_mul_tParam_pow_mul (oeisA385910 (a + 1 + b) a) a
      (isRatParam_biv_pow hS3 (a + 1 + b) _ hrle)
  · rw [if_neg hc, subst_tParam_zero]
    exact isRatParam_zero (2 * M - 2)

private theorem isRatParam_diag_all (k : ℕ) :
    IsRatParam (diagPole k) ((oeisA385910DiagSeries k).subst ternaryParamSeries) := by
  have hs : PowerSeries.HasSubst ternaryParamSeries :=
    hasSubst_of_coeff_zero coeff_zero_ternaryParam
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k'
    · exact ⟨0, 1 + Polynomial.X, by simp [diagPole, diagZero_subst_ternaryParam]⟩
    · refine ⟨3, -(Polynomial.X * (1 + 3 * Polynomial.X) ^ 2), ?_⟩
      have h3p : ((3 : Polynomial ℤ) : PowerSeries ℤ) = 3 := by
        have h2p : ((2 : Polynomial ℤ) : PowerSeries ℤ) = 2 := by
          simpa [one_add_one_eq_two] using Polynomial.coe_add (1 : Polynomial ℤ) 1
        have h := Polynomial.coe_add (2 : Polynomial ℤ) 1
        rw [h2p, Polynomial.coe_one] at h
        norm_num at h ⊢
        exact h
      have hcoe : ((-(Polynomial.X * (1 + 3 * Polynomial.X) ^ 2) : Polynomial ℤ) :
          PowerSeries ℤ) = -(PowerSeries.X * (1 + 3 * PowerSeries.X) ^ 2) := by
        simp [h3p]
      rw [show diagPole 1 = 1 by rfl, pow_one, hcoe, ← diagOne_subst_ternaryParam]
      ring
    · set M := k' + 2
      have hM : 2 ≤ M := by omega
      have hB : ∀ r ≤ M - 1,
          IsRatParam (diagPole r) ((PowerSeries.coeff r diagBiv).subst ternaryParamSeries) := by
        intro r hr
        simpa only [diagBiv, PowerSeries.coeff_mk] using ih r (by omega)
      have hcube := isRatParam_cube_rem hM ih
      have hBs2_rem : IsRatParam (2 * M - 2)
          ((PowerSeries.coeff M (diagBiv * s2Biv) -
            (1 + 6 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) *
              oeisA385910DiagSeries M).subst ternaryParamSeries) := by
        have hid : PowerSeries.coeff M (diagBiv * s2Biv) -
            (1 + 6 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) * oeisA385910DiagSeries M =
            PowerSeries.C 2 * PowerSeries.X *
              (PowerSeries.coeff M (diagBiv ^ 3) -
                3 * oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M) := by
          have hmul : diagBiv * s2Biv =
              diagBiv + PowerSeries.C (PowerSeries.C 2 * PowerSeries.X) * diagBiv ^ 3 := by
            simp only [s2Biv, map_mul, map_ofNat]; ring
          have hdM : PowerSeries.coeff M diagBiv = oeisA385910DiagSeries M := by simp [diagBiv]
          rw [hmul, map_add, PowerSeries.coeff_C_mul, hdM]
          simp only [map_ofNat]; ring
        rw [hid, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs, subst_tParam_C 2,
          PowerSeries.subst_X hs]
        exact isRatParam_C_mul_tParam_mul 2 hcube
      have hs3_rem : IsRatParam (2 * M - 2)
          ((PowerSeries.coeff M s3Biv -
            9 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2 *
              oeisA385910DiagSeries M).subst ternaryParamSeries) := by
        have hid : PowerSeries.coeff M s3Biv -
            9 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M =
            PowerSeries.C 3 * PowerSeries.X *
              (PowerSeries.coeff M (diagBiv ^ 3) -
                3 * oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M) := by
          have hrew : s3Biv =
              1 + PowerSeries.C (PowerSeries.C 3 * PowerSeries.X) * diagBiv ^ 3 := by
            simp [s3Biv, map_mul, map_ofNat]
          have h1z : PowerSeries.coeff M (1 : PowerSeries (PowerSeries ℤ)) = 0 := by
            rw [PowerSeries.coeff_one, if_neg (by omega)]
          rw [hrew, map_add, h1z, zero_add, PowerSeries.coeff_C_mul]
          simp only [map_ofNat]; ring
        rw [hid, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs, subst_tParam_C 3,
          PowerSeries.subst_X hs]
        exact isRatParam_C_mul_tParam_mul 3 hcube
      have hlhs_h := isRatParam_lhs_higher hM hB (isRatParam_s2Biv hB)
      have hrhs_h := isRatParam_rhs_higher hM (isRatParam_s3Biv hB)
      have hcomb : IsRatParam (2 * M - 2)
          (((1 - 3 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) *
            oeisA385910DiagSeries M).subst ternaryParamSeries) := by
        have halg : (1 - 3 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) *
            oeisA385910DiagSeries M =
            (PowerSeries.coeff M s3Biv -
              9 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2 * oeisA385910DiagSeries M) +
            (PowerSeries.coeff M (diagSubstTrunc 3 M s3Biv) - PowerSeries.coeff M s3Biv) -
            (PowerSeries.coeff M (diagBiv * s2Biv) -
              (1 + 6 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) * oeisA385910DiagSeries M) -
            (PowerSeries.coeff M (diagBiv * diagSubstTrunc 2 M s2Biv) -
              PowerSeries.coeff M (diagBiv * s2Biv)) := by
          rw [master_diag_eq M]; ring
        rw [halg, PowerSeries.subst_sub hs, PowerSeries.subst_sub hs, PowerSeries.subst_add hs]
        exact isRatParam_sub (isRatParam_sub (isRatParam_add hs3_rem hrhs_h) hBs2_rem) hlhs_h
      rcases hcomb with ⟨e, P, hP⟩
      refine ⟨e, (1 + Polynomial.X) * P, ?_⟩
      have h13u : (1 + PowerSeries.X) *
          (1 - 3 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2).subst ternaryParamSeries =
          1 - 2 * PowerSeries.X := by
        have h3 : (3 : PowerSeries ℤ).subst ternaryParamSeries = 3 := by
          simpa using subst_tParam_C 3
        rw [PowerSeries.subst_sub hs, subst_tParam_one, PowerSeries.subst_mul hs,
          PowerSeries.subst_mul hs, h3, PowerSeries.subst_X hs, PowerSeries.subst_pow hs,
          diagZero_subst_ternaryParam]
        calc (1 + PowerSeries.X) * (1 - 3 * ternaryParamSeries * (1 + PowerSeries.X) ^ 2)
            = (1 + PowerSeries.X) - 3 * ((1 + PowerSeries.X) ^ 3 * ternaryParamSeries) := by ring
          _ = (1 + PowerSeries.X) - 3 * PowerSeries.X := by rw [one_add_X_cubed_mul_ternaryParam]
          _ = 1 - 2 * PowerSeries.X := by ring
      have hdp : diagPole M = (2 * M - 2) + 1 := by
        simp only [diagPole, show M ≠ 0 by omega, reduceIte]; omega
      have hcoe : (((1 + Polynomial.X) * P : Polynomial ℤ) : PowerSeries ℤ) =
          (1 + PowerSeries.X) * (P : PowerSeries ℤ) := by simp
      rw [hdp, pow_succ, hcoe, ← hP, PowerSeries.subst_mul hs, ← h13u]
      ring

/-- All-order subdiagonal rationality theorem for OEIS A385910: for every `m >= 1`, the `m`-th
subdiagonal series `D_m(t) = sum_{n >= 0} T(n + 1 + m, n) t^n` becomes a rational function of `u`
with integer-polynomial numerator divisible by `u` and denominator `(1 + u)^e * (1 - 2u)^{2m - 1}`
upon substituting `t(u) = u * (1 + u)^{-3}`. The pole-order bound `2m - 1` at `u = 1 / 2` is sharp
at `m = 1` (order `1`) and `m = 2` (order `3`). -/
theorem oeisA385910DiagSeries_rational_param (m : ℕ) (hm : 1 ≤ m) :
    ∃ (e : ℕ) (P : Polynomial ℤ),
      (1 + PowerSeries.X) ^ e * (1 - 2 * PowerSeries.X) ^ (2 * m - 1) *
          (oeisA385910DiagSeries m).subst ternaryParamSeries =
        PowerSeries.X * (P : PowerSeries ℤ) := by
  obtain ⟨e, P, hP⟩ := isRatParam_diag_all m
  have hdp : diagPole m = 2 * m - 1 := by simp [diagPole, show m ≠ 0 by omega]
  rw [hdp] at hP
  have hP0 : Polynomial.coeff P 0 = 0 := by
    have hc0 := congr_arg (PowerSeries.coeff 0) hP
    rw [Polynomial.coeff_coe] at hc0
    rw [← hc0]
    have hDm0 : PowerSeries.coeff 0 ((oeisA385910DiagSeries m).subst ternaryParamSeries) = 0 := by
      rw [coeff_subst_eq_sum coeff_zero_ternaryParam _ 0 1 (by omega), Finset.sum_range_one]
      have hz : PowerSeries.coeff 0 (oeisA385910DiagSeries m) = 0 := by
        simp [oeisA385910DiagSeries, oeisA385910_col_zero]; omega
      rw [hz, zero_mul]
    simp [PowerSeries.coeff_zero_eq_constantCoeff,
      show PowerSeries.constantCoeff ((oeisA385910DiagSeries m).subst ternaryParamSeries) = 0
        by simpa using hDm0]
  let Q : Polynomial ℤ :=
    ∑ i ∈ Finset.range P.natDegree, Polynomial.C (P.coeff (i + 1)) * Polynomial.X ^ i
  have hPQ : P = Polynomial.X * Q := Polynomial.ext fun n => by
    rcases n with _ | n'
    · simp [hP0]
    · simp only [Q, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases hlt : n' < P.natDegree
      · rw [if_pos (Finset.mem_range.mpr hlt)]
      · rw [if_neg (fun hm => hlt (Finset.mem_range.mp hm))]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hPQ, Polynomial.coe_mul, Polynomial.coe_X] at hP
  exact ⟨e, Q, hP⟩

/-! ## Section 4: Universal Kummer valuation law, Conjecture (C.1), and mod-4 structure -/

/-- A natural number `m` is Fibbinary (OEIS A003714) if its binary expansion contains no two
adjacent `1`-bits. -/
def IsFibbinary (m : ℕ) : Prop :=
  m &&& (m >>> 1) = 0

/-- The canonical strictly increasing `0`-indexed enumeration of the Fibbinary numbers
(OEIS A003714: `0, 1, 2, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21, ...`). -/
noncomputable def fibbinarySeq (k : ℕ) : ℕ :=
  Nat.nth IsFibbinary k

/-- The count of high isolated `1`-bits of `m`: positions `r >= 1` such that bit `r` of `m` is `1`
and either `r = 1` or bit `r - 2` of `m` is `0` (equivalently, the binary digit sum of
`m & ~(4*m | 1)`). -/
def isolatedHighOnes (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter fun r =>
    m.testBit r = true ∧ (r = 1 ∨ m.testBit (r - 2) = false)).card

private theorem sum_digits_two_step (n : ℕ) :
    (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.digits_eq_cons_digits_div (by omega) hn, List.sum_cons]

private theorem sum_digits_two_mul (n : ℕ) :
    (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  rw [sum_digits_two_step, Nat.mul_mod_right, zero_add, Nat.mul_div_cancel_left n (by omega)]

private theorem sum_digits_two_mul_add_one (n : ℕ) :
    (Nat.digits 2 (2 * n + 1)).sum = 1 + (Nat.digits 2 n).sum := by
  rw [sum_digits_two_step, show (2 * n + 1) % 2 = 1 by omega,
    show (2 * n + 1) / 2 = n by omega]

private theorem sum_digits_add_le (p a b : ℕ) (hp : p.Prime) :
    (Nat.digits p (a + b)).sum ≤ (Nat.digits p a).sum + (Nat.digits p b).sum := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := sub_one_mul_padicValNat_factorial (p := p) a
  have h2 := sub_one_mul_padicValNat_factorial (p := p) b
  have h3 := sub_one_mul_padicValNat_factorial (p := p) (a + b)
  have hle1 : (Nat.digits p a).sum ≤ a := by
    have := Nat.digit_sum_le p a
    exact this
  have hle2 : (Nat.digits p b).sum ≤ b := Nat.digit_sum_le p b
  have hle3 : (Nat.digits p (a + b)).sum ≤ a + b := Nat.digit_sum_le p (a + b)
  have hvd : padicValNat p a.factorial + padicValNat p b.factorial ≤
      padicValNat p (a + b).factorial := by
    have hch : (a + b).factorial = Nat.choose (a + b) a * (a.factorial * b.factorial) := by
      have hm := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
      rw [Nat.add_sub_cancel_left] at hm
      linarith
    rw [hch, padicValNat.mul (ne_of_gt (Nat.choose_pos (by omega)))
        (mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)),
      padicValNat.mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)]
    omega
  have hmul : (p - 1) * (padicValNat p a.factorial + padicValNat p b.factorial) ≤
      (p - 1) * padicValNat p (a + b).factorial := Nat.mul_le_mul_left (p - 1) hvd
  rw [mul_add, h1, h2, h3] at hmul
  omega

/-- Universal all-prime Kummer `p`-adic valuation law for OEIS A385912: for every prime `p` and
every integer `n >= 2`,
`(p - 1) * v_p(a(n)) + (p - 1) * v_p(3 * (3n - 2)) + s_p(3n - 2)` equals
`(p - 1) * v_p(25n - 26) + s_p(n - 1) + s_p(2n - 1)`,
where `s_p(m) = (Nat.digits p m).sum` is the sum of the base-`p` digits of `m`. -/
theorem oeisA385912_padicValNat_law {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    (p - 1) * padicValNat p (oeisA385912 n) +
        (p - 1) * padicValNat p (3 * (3 * n - 2)) +
        (Nat.digits p (3 * n - 2)).sum =
      (p - 1) * padicValNat p (25 * n - 26) +
        (Nat.digits p (n - 1)).sum + (Nat.digits p (2 * n - 1)).sum := by
  have : Fact p.Prime := ⟨hp⟩
  have hcf := (oeisA385912_closed_forms n hn).1
  have han : oeisA385912 n ≠ 0 :=
    ne_of_gt (oeisA385912_pos_and_ratio_bounds.1 n (by omega))
  have hch_ne : Nat.choose (3 * n - 2) (n - 1) ≠ 0 :=
    ne_of_gt (Nat.choose_pos (by omega))
  have hv := congr_arg (padicValNat p) hcf
  rw [padicValNat.mul (by omega) han, padicValNat.mul (by omega) hch_ne] at hv
  have hmul := congr_arg ((p - 1) * ·) hv
  simp only [mul_add] at hmul
  have hkum := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p)
    (show n - 1 ≤ 3 * n - 2 by omega)
  rw [show 3 * n - 2 - (n - 1) = 2 * n - 1 by omega] at hkum
  have hle : (Nat.digits p (3 * n - 2)).sum ≤
      (Nat.digits p (n - 1)).sum + (Nat.digits p (2 * n - 1)).sum := by
    have h := sum_digits_add_le p (n - 1) (2 * n - 1) hp
    rwa [show n - 1 + (2 * n - 1) = 3 * n - 2 by omega] at h
  omega

private theorem sum_digits_three_mul_le (m : ℕ) :
    (Nat.digits 2 (3 * m)).sum ≤ 2 * (Nat.digits 2 m).sum := by
  have h := sum_digits_add_le 2 m (2 * m) Nat.prime_two
  rw [show m + 2 * m = 3 * m by omega, sum_digits_two_mul] at h
  omega

/-- Exact `2`-adic valuation laws for OEIS A385912 at odd and even indices:
(i) for every `m >= 0`, `v_2(a(2m + 1)) + s_2(3m) = 2 * s_2(m)`;
(ii) for every `m >= 1`, `v_2(a(2m)) + s_2(6m - 3) = 1 + v_2(25m - 13) + 2 * s_2(2m - 1)` and
`2 <= v_2(a(2m))` (so `4 | a(2m)` for every `m >= 1`). -/
theorem oeisA385912_two_adic_laws :
    (∀ m : ℕ,
      padicValNat 2 (oeisA385912 (2 * m + 1)) + (Nat.digits 2 (3 * m)).sum =
        2 * (Nat.digits 2 m).sum) ∧
      ∀ m : ℕ, 1 ≤ m →
        padicValNat 2 (oeisA385912 (2 * m)) + (Nat.digits 2 (6 * m - 3)).sum =
          1 + padicValNat 2 (25 * m - 13) + 2 * (Nat.digits 2 (2 * m - 1)).sum ∧
          2 ≤ padicValNat 2 (oeisA385912 (2 * m)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun m => ?_, fun m hm => ?_⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp [oeisA385912]
    · have hlaw := oeisA385912_padicValNat_law Nat.prime_two (n := 2 * m + 1) (by omega)
      simp only [show 2 - 1 = 1 by omega, one_mul,
        show 3 * (2 * m + 1) - 2 = 2 * (3 * m) + 1 by omega,
        show 25 * (2 * m + 1) - 26 = 50 * m - 1 by omega,
        show 2 * m + 1 - 1 = 2 * m by omega,
        show 2 * (2 * m + 1) - 1 = 2 * (2 * m) + 1 by omega] at hlaw
      have hv1 : padicValNat 2 (3 * (2 * (3 * m) + 1)) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by omega)
      have hv2 : padicValNat 2 (50 * m - 1) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by omega)
      rw [hv1, hv2, sum_digits_two_mul_add_one, sum_digits_two_mul,
        sum_digits_two_mul_add_one, sum_digits_two_mul] at hlaw
      omega
  · have hlaw := oeisA385912_padicValNat_law Nat.prime_two (n := 2 * m) (by omega)
    simp only [show 2 - 1 = 1 by omega, one_mul,
      show 3 * (2 * m) - 2 = 2 * (3 * m - 1) by omega,
      show 25 * (2 * m) - 26 = 2 * (25 * m - 13) by omega,
      show 2 * (2 * m) - 1 = 2 * (2 * m - 1) + 1 by omega] at hlaw
    have hv1 : padicValNat 2 (3 * (2 * (3 * m - 1))) = 1 + padicValNat 2 (3 * m - 1) := by
      rw [show 3 * (2 * (3 * m - 1)) = 2 * (3 * (3 * m - 1)) by ring,
        padicValNat.mul (by omega) (by omega), padicValNat.self (by omega),
        padicValNat.mul (by omega) (by omega),
        padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by omega), zero_add]
    have hv2 : padicValNat 2 (2 * (25 * m - 13)) = 1 + padicValNat 2 (25 * m - 13) := by
      rw [padicValNat.mul (by omega) (by omega), padicValNat.self (by omega)]
    have h6m3 : (Nat.digits 2 (6 * m - 3)).sum =
        (Nat.digits 2 (3 * m - 1)).sum + padicValNat 2 (3 * m - 1) := by
      have hleg1 := sub_one_mul_padicValNat_factorial (p := 2) (6 * m - 3)
      have hleg2 := sub_one_mul_padicValNat_factorial (p := 2) (6 * m - 2)
      simp only [show 2 - 1 = 1 by omega, one_mul] at hleg1 hleg2
      have hfact : (6 * m - 2).factorial = (6 * m - 2) * (6 * m - 3).factorial := by
        have hs : 6 * m - 2 = (6 * m - 3) + 1 := by omega
        rw [hs, Nat.factorial_succ]
      have hvf : padicValNat 2 (6 * m - 2).factorial =
          1 + padicValNat 2 (3 * m - 1) + padicValNat 2 (6 * m - 3).factorial := by
        rw [hfact, padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
          show 6 * m - 2 = 2 * (3 * m - 1) by omega,
          padicValNat.mul (by omega) (by omega), padicValNat.self (by omega), add_assoc]
      have hd62 : (Nat.digits 2 (6 * m - 2)).sum = (Nat.digits 2 (3 * m - 1)).sum := by
        rw [show 6 * m - 2 = 2 * (3 * m - 1) by omega, sum_digits_two_mul]
      have hle1 : (Nat.digits 2 (6 * m - 3)).sum ≤ 6 * m - 3 := Nat.digit_sum_le 2 _
      have hle2 : (Nat.digits 2 (6 * m - 2)).sum ≤ 6 * m - 2 := Nat.digit_sum_le 2 _
      omega
    rw [hv1, hv2, sum_digits_two_mul, sum_digits_two_mul_add_one] at hlaw
    have heq : padicValNat 2 (oeisA385912 (2 * m)) + (Nat.digits 2 (6 * m - 3)).sum =
        1 + padicValNat 2 (25 * m - 13) + 2 * (Nat.digits 2 (2 * m - 1)).sum := by omega
    refine ⟨heq, ?_⟩
    have hle : (Nat.digits 2 (6 * m - 3)).sum ≤ 2 * (Nat.digits 2 (2 * m - 1)).sum := by
      simpa [show 3 * (2 * m - 1) = 6 * m - 3 by omega] using sum_digits_three_mul_le (2 * m - 1)
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hq1 : 1 ≤ q := by omega
      have hstrict : (Nat.digits 2 (6 * (q + q) - 3)).sum + 1 ≤
          2 * (Nat.digits 2 (2 * (q + q) - 1)).sum := by
        have hd1 : (Nat.digits 2 (2 * (q + q) - 1)).sum =
            2 + (Nat.digits 2 (q - 1)).sum := by
          rw [show 2 * (q + q) - 1 = 2 * (2 * (q - 1) + 1) + 1 by omega,
            sum_digits_two_mul_add_one, sum_digits_two_mul_add_one]
          omega
        have hd3 : (Nat.digits 2 (6 * (q + q) - 3)).sum =
            1 + (Nat.digits 2 (3 * (q - 1) + 2)).sum := by
          rw [show 6 * (q + q) - 3 = 2 * (2 * (3 * (q - 1) + 2)) + 1 by omega,
            sum_digits_two_mul_add_one, sum_digits_two_mul]
        have hadd := sum_digits_add_le 2 (3 * (q - 1)) 2 Nat.prime_two
        have hd2 : (Nat.digits 2 2).sum = 1 := by simp
        have h3q := sum_digits_three_mul_le (q - 1)
        omega
      omega
    · have hdvd : 2 ∣ 25 * (2 * q + 1) - 13 := by omega
      have hv_pos : 1 ≤ padicValNat 2 (25 * (2 * q + 1) - 13) :=
        one_le_padicValNat_of_dvd (by omega) hdvd
      omega

/-- Universal mod-`4` binomial reduction: `a(n) mod 4 = choose(3n - 2, n - 1) mod 4` for every
`n >= 1`. -/
theorem oeisA385912_mod_four_eq_choose (n : ℕ) (hn : 1 ≤ n) :
    oeisA385912 n % 4 = Nat.choose (3 * n - 2) (n - 1) % 4 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [oeisA385912]
  · rw [(oeisA385912_closed_forms n hn2).2.2.2]
    omega

private theorem testBit_two_mul (n k : ℕ) :
    (2 * n).testBit k = if k = 0 then false else n.testBit (k - 1) := by
  rcases k with _ | k'
  · simp [Nat.testBit_zero]
  · simp [Nat.testBit_succ, Nat.mul_div_cancel_left n (show 0 < 2 by omega)]

private theorem testBit_two_mul_add_one (n k : ℕ) :
    (2 * n + 1).testBit k = if k = 0 then true else n.testBit (k - 1) := by
  rcases k with _ | k'
  · simp [Nat.testBit_zero]
  · simp [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]

private theorem isFibbinary_zero : IsFibbinary 0 := by simp [IsFibbinary]

private theorem isFibbinary_two_mul_iff (j : ℕ) : IsFibbinary (2 * j) ↔ IsFibbinary j := by
  unfold IsFibbinary
  constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro i
  · have hi := congr_arg (fun x => x.testBit (i + 1)) h
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit,
      testBit_two_mul] at hi ⊢
    rw [show 1 + (i + 1) - 1 = 1 + i by omega] at hi
    simpa using hi
  · rcases i with _ | i'
    · simp
    · have hi := congr_arg (fun x => x.testBit i') h
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit,
        testBit_two_mul] at hi ⊢
      rw [show 1 + (i' + 1) - 1 = 1 + i' by omega]
      simpa using hi

private theorem isFibbinary_four_mul_add_one_iff (j : ℕ) :
    IsFibbinary (4 * j + 1) ↔ IsFibbinary j := by
  unfold IsFibbinary
  have htb : ∀ k : ℕ, (4 * j + 1).testBit k =
      if k = 0 then true else if k = 1 then false else j.testBit (k - 2) := by
    intro k
    have hrew : 4 * j + 1 = 2 * (2 * j) + 1 := by omega
    rw [hrew]
    rcases k with _ | _ | k'
    · simp [testBit_two_mul_add_one]
    · simp [testBit_two_mul_add_one]
    · simp [testBit_two_mul_add_one, testBit_two_mul]
  constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro i
  · have hi := congr_arg (fun x => x.testBit (i + 2)) h
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, htb] at hi ⊢
    rw [show 1 + (i + 2) - 2 = 1 + i by omega] at hi
    simpa using hi
  · rcases i with _ | _ | i'
    · simp [htb]
    · simp [htb]
    · have hi := congr_arg (fun x => x.testBit i') h
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, htb] at hi ⊢
      rw [show 1 + (i' + 1 + 1) - 2 = 1 + i' by omega]
      simpa using hi

private theorem not_isFibbinary_four_mul_add_three (j : ℕ) : ¬ IsFibbinary (4 * j + 3) := by
  unfold IsFibbinary
  intro h
  have h0 := congr_arg (fun x => x.testBit 0) h
  have hrew : 4 * j + 3 = 2 * (2 * j + 1) + 1 := by omega
  simp [hrew, testBit_two_mul_add_one] at h0

private theorem sum_digits_three_mul_fibbinary (m : ℕ) :
    (IsFibbinary m → (Nat.digits 2 (3 * m)).sum = 2 * (Nat.digits 2 m).sum) ∧
      (¬ IsFibbinary m → (Nat.digits 2 (3 * m)).sum + 2 ≤ 2 * (Nat.digits 2 m).sum) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨fun _ => by simp, fun h => absurd isFibbinary_zero h⟩
    · rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨t, rfl⟩
      · rw [show j + j = 2 * j by omega, isFibbinary_two_mul_iff,
          show 3 * (2 * j) = 2 * (3 * j) by omega, sum_digits_two_mul, sum_digits_two_mul]
        exact ih j (by omega)
      · rcases Nat.even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show 2 * (j + j) + 1 = 4 * j + 1 by omega, isFibbinary_four_mul_add_one_iff]
          have hd1 : (Nat.digits 2 (4 * j + 1)).sum = 1 + (Nat.digits 2 j).sum := by
            rw [show 4 * j + 1 = 2 * (2 * j) + 1 by omega, sum_digits_two_mul_add_one,
              sum_digits_two_mul]
          have hd3 : (Nat.digits 2 (3 * (4 * j + 1))).sum = 2 + (Nat.digits 2 (3 * j)).sum := by
            rw [show 3 * (4 * j + 1) = 2 * (2 * (3 * j) + 1) + 1 by omega,
              sum_digits_two_mul_add_one, sum_digits_two_mul_add_one]
            omega
          rw [hd1, hd3]
          rcases eq_or_ne j 0 with rfl | hj0
          · exact ⟨fun _ => by simp, fun h => absurd isFibbinary_zero h⟩
          · obtain ⟨ih1, ih2⟩ := ih j (by omega)
            exact ⟨fun h => by have := ih1 h; omega, fun h => by have := ih2 h; omega⟩
        · rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega]
          refine ⟨fun h => absurd h (not_isFibbinary_four_mul_add_three j), fun _ => ?_⟩
          have hd1 : (Nat.digits 2 (4 * j + 3)).sum = 2 + (Nat.digits 2 j).sum := by
            rw [show 4 * j + 3 = 2 * (2 * j + 1) + 1 by omega, sum_digits_two_mul_add_one,
              sum_digits_two_mul_add_one]
            omega
          have hd3 : (Nat.digits 2 (3 * (4 * j + 3))).sum =
              1 + (Nat.digits 2 (3 * j + 2)).sum := by
            rw [show 3 * (4 * j + 3) = 2 * (2 * (3 * j + 2)) + 1 by omega,
              sum_digits_two_mul_add_one, sum_digits_two_mul]
          have hadd := sum_digits_add_le 2 (3 * j) 2 Nat.prime_two
          have hd2 : (Nat.digits 2 2).sum = 1 := by simp
          have h3j := sum_digits_three_mul_le j
          omega

/-- Equivalent bitwise, binary-carry, and central-trinomial characterizations of the Fibbinary
numbers (OEIS A003714): for every `m >= 0`, `IsFibbinary m` holds iff `m &&& (2 * m) = 0`, iff
`s_2(3m) = 2 * s_2(m)`, iff `choose(3m, m)` is odd. -/
theorem isFibbinary_tfae (m : ℕ) :
    (IsFibbinary m ↔ m &&& (2 * m) = 0) ∧
      (IsFibbinary m ↔ (Nat.digits 2 (3 * m)).sum = 2 * (Nat.digits 2 m).sum) ∧
      (IsFibbinary m ↔ Odd (Nat.choose (3 * m) m)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : IsFibbinary m ↔ m &&& (2 * m) = 0 := by
    unfold IsFibbinary
    constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro i
    · rcases i with _ | i'
      · simp
      · have hi := congr_arg (fun x => x.testBit i') h
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hi ⊢
        rw [testBit_two_mul, if_neg (by omega), Nat.add_sub_cancel, Bool.and_comm]
        rwa [Nat.add_comm 1 i'] at hi
    · have hi := congr_arg (fun x => x.testBit (i + 1)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit,
        testBit_two_mul, show i + 1 ≠ 0 by omega, reduceIte, Nat.add_sub_cancel] at hi ⊢
      rw [Nat.add_comm 1 i, Bool.and_comm]
      exact hi
  obtain ⟨hf1, hf2⟩ := sum_digits_three_mul_fibbinary m
  have h2 : IsFibbinary m ↔ (Nat.digits 2 (3 * m)).sum = 2 * (Nat.digits 2 m).sum :=
    ⟨hf1, fun heq => by by_contra hn; have := hf2 hn; omega⟩
  have hkum := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2)
    (show m ≤ 3 * m by omega)
  simp only [show 2 - 1 = 1 by omega, one_mul, show 3 * m - m = 2 * m by omega,
    sum_digits_two_mul] at hkum
  have hle := sum_digits_three_mul_le m
  have hodd : Odd (Nat.choose (3 * m) m) ↔ padicValNat 2 (Nat.choose (3 * m) m) = 0 := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    constructor
    · exact padicValNat.eq_zero_of_not_dvd
    · intro hv hd
      have := one_le_padicValNat_of_dvd (ne_of_gt (Nat.choose_pos (by omega))) hd
      omega
  exact ⟨h1, h2, h2.trans (by rw [hodd]; omega)⟩

/-- Resolution of Paul D. Hanna's Fibbinary parity conjecture on OEIS A385912: for every `n >= 1`,
`a(n)` is odd if and only if `n = 2*m + 1` where `m` is Fibbinary (OEIS A003714). -/
theorem oeisA385912_odd_iff {n : ℕ} (hn : 1 ≤ n) :
    Odd (oeisA385912 n) ↔ ∃ m : ℕ, IsFibbinary m ∧ n = 2 * m + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have han : oeisA385912 n ≠ 0 := ne_of_gt (oeisA385912_pos_and_ratio_bounds.1 n hn)
  have hodd : Odd (oeisA385912 n) ↔ padicValNat 2 (oeisA385912 n) = 0 := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact ⟨padicValNat.eq_zero_of_not_dvd,
      fun hv hd => by have := one_le_padicValNat_of_dvd han hd; omega⟩
  rw [hodd]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm1 : 1 ≤ m := by omega
    have hv2 := (oeisA385912_two_adic_laws.2 m hm1).2
    rw [show m + m = 2 * m by omega]
    exact ⟨fun hv => by omega, fun ⟨k, _, hk⟩ => by omega⟩
  · have hlaw := oeisA385912_two_adic_laws.1 m
    have hle := sum_digits_three_mul_le m
    constructor
    · intro hv
      refine ⟨m, (isFibbinary_tfae m).2.1.mpr (by omega), rfl⟩
    · rintro ⟨k, hk, heq⟩
      have hkm : k = m := by omega
      subst hkm
      have hd := (isFibbinary_tfae k).2.1.mp hk
      omega

private theorem infinite_isFibbinary : {m : ℕ | IsFibbinary m}.Infinite := by
  have hpow : ∀ k : ℕ, IsFibbinary (2 ^ k) := by
    intro k
    induction k with
    | zero => exact (isFibbinary_four_mul_add_one_iff 0).mpr isFibbinary_zero
    | succ k ih =>
      rw [pow_succ']
      exact (isFibbinary_two_mul_iff (2 ^ k)).mpr ih
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ k) ?_ hpow
  intro a b hab
  exact Nat.pow_right_injective (by omega) hab

/-- Enumeration form of Paul D. Hanna's Fibbinary parity conjecture on OEIS A385912 in terms of the
strictly increasing `0`-indexed OEIS A003714 sequence `fibbinarySeq`: for every `n >= 1`, `a(n)` is
odd if and only if `n = 2 * A003714(k) + 1` for some `k >= 0`. -/
theorem oeisA385912_odd_iff_fibbinarySeq :
    StrictMono fibbinarySeq ∧
      Set.range fibbinarySeq = {m : ℕ | IsFibbinary m} ∧
      ∀ n : ℕ, 1 ≤ n → (Odd (oeisA385912 n) ↔ ∃ k : ℕ, n = 2 * fibbinarySeq k + 1) := by
  have hmono : StrictMono fibbinarySeq := Nat.nth_strictMono infinite_isFibbinary
  have hrange : Set.range fibbinarySeq = {m : ℕ | IsFibbinary m} :=
    Nat.range_nth_of_infinite infinite_isFibbinary
  refine ⟨hmono, hrange, fun n hn => ?_⟩
  rw [oeisA385912_odd_iff hn]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hmem : m ∈ Set.range fibbinarySeq := by rw [hrange]; exact hm
    rcases hmem with ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨fibbinarySeq k, ?_, rfl⟩
    have hmem : fibbinarySeq k ∈ {m : ℕ | IsFibbinary m} := by
      rw [← hrange]
      exact ⟨k, rfl⟩
    exact hmem

/-- Strict parity/mod-`4` dichotomy for OEIS A385912: every term `a(n)` (`n >= 1`) is either odd or
divisible by `4`; in particular, `a(n) != 2 (mod 4)` for all `n >= 1`. -/
theorem oeisA385912_odd_or_four_dvd {n : ℕ} (hn : 1 ≤ n) :
    (Odd (oeisA385912 n) ∨ 4 ∣ oeisA385912 n) ∧ oeisA385912 n % 4 ≠ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdich : Odd (oeisA385912 n) ∨ 4 ∣ oeisA385912 n := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · right
      rw [show m + m = 2 * m by omega]
      have hv := (oeisA385912_two_adic_laws.2 m (by omega)).2
      exact (show 4 = 2 ^ 2 by norm_num) ▸ dvd_trans (pow_dvd_pow 2 hv) pow_padicValNat_dvd
    · by_cases hm : IsFibbinary m
      · left
        exact (oeisA385912_odd_iff hn).mpr ⟨m, hm, rfl⟩
      · right
        have hlaw := oeisA385912_two_adic_laws.1 m
        have h2 := (sum_digits_three_mul_fibbinary m).2 hm
        have hv : 2 ≤ padicValNat 2 (oeisA385912 (2 * m + 1)) := by omega
        exact (show 4 = 2 ^ 2 by norm_num) ▸ dvd_trans (pow_dvd_pow 2 hv) pow_padicValNat_dvd
  refine ⟨hdich, ?_⟩
  rcases hdich with ⟨q, hq⟩ | ⟨q, hq⟩ <;> omega

private def oddFact (n : ℕ) : ℕ :=
  n.factorial / 2 ^ padicValNat 2 n.factorial

private theorem fact_eq_pow_mul_oddFact (n : ℕ) :
    n.factorial = 2 ^ padicValNat 2 n.factorial * oddFact n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm

private theorem oddFact_odd (n : ℕ) : Odd (oddFact n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hd
  rcases hd with ⟨q, hq⟩
  have hf := fact_eq_pow_mul_oddFact n
  rw [hq, ← mul_assoc, ← pow_succ] at hf
  have hdvd : 2 ^ (padicValNat 2 n.factorial + 1) ∣ n.factorial := ⟨q, hf⟩
  have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp hdvd
  omega

private theorem oddFact_two_mul_add_one (N : ℕ) :
    (oddFact (2 * N + 1) : ℤ) ≡ (2 * N + 1 : ℤ) * (oddFact (2 * N) : ℤ) [ZMOD 4] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 (2 * N + 1).factorial = padicValNat 2 (2 * N).factorial := by
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
      padicValNat.eq_zero_of_not_dvd (by omega), zero_add]
  have heq : oddFact (2 * N + 1) = (2 * N + 1) * oddFact (2 * N) := by
    have h1 := fact_eq_pow_mul_oddFact (2 * N + 1)
    have h2 := fact_eq_pow_mul_oddFact (2 * N)
    conv_rhs at h1 => rw [hv]
    conv_lhs at h1 => rw [Nat.factorial_succ, h2]
    have h1' : 2 ^ padicValNat 2 (2 * N).factorial * ((2 * N + 1) * oddFact (2 * N)) =
        2 ^ padicValNat 2 (2 * N).factorial * oddFact (2 * N + 1) := by rw [← h1]; ring
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) h1').symm
  rw [heq]
  push_cast
  exact Int.ModEq.rfl

private theorem oddFact_two_mul (N : ℕ) :
    (oddFact (2 * N) : ℤ) ≡ (-1 : ℤ) ^ (N / 2) * (oddFact N : ℤ) [ZMOD 4] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction N with
  | zero => simp [oddFact]
  | succ N ih =>
    have hfact : 2 ^ padicValNat 2 (2 * (N + 1)).factorial * oddFact (2 * (N + 1)) =
        (2 * N + 2) * (2 * N + 1) *
          (2 ^ padicValNat 2 (2 * N).factorial * oddFact (2 * N)) := by
      rw [← fact_eq_pow_mul_oddFact, ← fact_eq_pow_mul_oddFact,
        show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hN1 : (N + 1) * oddFact N = 2 ^ padicValNat 2 (N + 1) * oddFact (N + 1) := by
      have h1 := fact_eq_pow_mul_oddFact (N + 1)
      have h2 := fact_eq_pow_mul_oddFact N
      have hv : padicValNat 2 (N + 1).factorial =
          padicValNat 2 (N + 1) + padicValNat 2 N.factorial := by
        rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero N)]
      conv_rhs at h1 => rw [hv, pow_add]
      conv_lhs at h1 => rw [Nat.factorial_succ, h2]
      have h1' : 2 ^ padicValNat 2 N.factorial * ((N + 1) * oddFact N) =
          2 ^ padicValNat 2 N.factorial * (2 ^ padicValNat 2 (N + 1) * oddFact (N + 1)) :=
        (by ring : _ = (N + 1) * (2 ^ padicValNat 2 N.factorial * oddFact N)).trans
          (h1.trans (by ring))
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) h1'
    have hrel : oddFact (2 * (N + 1)) * oddFact N =
        (2 * N + 1) * oddFact (2 * N) * oddFact (N + 1) := by
      have hv : padicValNat 2 (2 * (N + 1)).factorial =
          1 + padicValNat 2 (N + 1) + padicValNat 2 (2 * N).factorial := by
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Nat.factorial_succ,
          padicValNat.mul (by omega) (Nat.factorial_ne_zero _), Nat.factorial_succ,
          padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
          padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * N + 1 by omega), zero_add,
          show 2 * N + 1 + 1 = 2 * (N + 1) by omega,
          padicValNat.mul (by omega) (by omega), padicValNat.self (by omega)]
      have hmul : 2 ^ padicValNat 2 (2 * (N + 1)).factorial *
          (oddFact (2 * (N + 1)) * oddFact N) =
          2 ^ padicValNat 2 (2 * (N + 1)).factorial *
          ((2 * N + 1) * oddFact (2 * N) * oddFact (N + 1)) := by
        calc 2 ^ padicValNat 2 (2 * (N + 1)).factorial * (oddFact (2 * (N + 1)) * oddFact N)
            = (2 ^ padicValNat 2 (2 * (N + 1)).factorial * oddFact (2 * (N + 1))) *
                oddFact N := by ring
          _ = 2 * ((N + 1) * oddFact N) * (2 * N + 1) *
                2 ^ padicValNat 2 (2 * N).factorial * oddFact (2 * N) := by rw [hfact]; ring
          _ = (2 ^ 1 * 2 ^ padicValNat 2 (N + 1) * 2 ^ padicValNat 2 (2 * N).factorial) *
                ((2 * N + 1) * oddFact (2 * N) * oddFact (N + 1)) := by rw [hN1]; ring
          _ = 2 ^ padicValNat 2 (2 * (N + 1)).factorial *
                ((2 * N + 1) * oddFact (2 * N) * oddFact (N + 1)) := by
                rw [hv, pow_add, pow_add, pow_one]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul
    have hoddsq : ∀ x : ℕ, Odd x → (x : ℤ) * (x : ℤ) ≡ 1 [ZMOD 4] := by
      rintro x ⟨q, rfl⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨-(q : ℤ) * ((q : ℤ) + 1), ?_⟩
      push_cast
      ring
    have hcong : (oddFact (2 * (N + 1)) : ℤ) * ((oddFact N : ℤ) * (oddFact N : ℤ)) ≡
        (-1 : ℤ) ^ ((N + 1) / 2) * (oddFact (N + 1) : ℤ) *
          ((oddFact N : ℤ) * (oddFact N : ℤ)) [ZMOD 4] := by
      have hrelz : (oddFact (2 * (N + 1)) : ℤ) * (oddFact N : ℤ) =
          (2 * N + 1 : ℤ) * (oddFact (2 * N) : ℤ) * (oddFact (N + 1) : ℤ) := by
        exact_mod_cast hrel
      have hsign : (2 * N + 1 : ℤ) * (-1 : ℤ) ^ (N / 2) ≡
          (-1 : ℤ) ^ ((N + 1) / 2) [ZMOD 4] := by
        rcases Nat.even_or_odd N with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · have hd1 : (q + q) / 2 = q := by omega
          have hd2 : (q + q + 1) / 2 = q := by omega
          rw [hd1, hd2, Int.modEq_iff_dvd]
          refine ⟨-(q : ℤ) * (-1 : ℤ) ^ q, ?_⟩
          push_cast
          ring
        · have hd1 : (2 * q + 1) / 2 = q := by omega
          have hd2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
          rw [hd1, hd2, pow_succ, Int.modEq_iff_dvd]
          refine ⟨-((q : ℤ) + 1) * (-1 : ℤ) ^ q, ?_⟩
          push_cast
          ring
      calc (oddFact (2 * (N + 1)) : ℤ) * ((oddFact N : ℤ) * (oddFact N : ℤ))
          = ((oddFact (2 * (N + 1)) : ℤ) * (oddFact N : ℤ)) * (oddFact N : ℤ) := by ring
        _ = (2 * N + 1 : ℤ) * (oddFact (2 * N) : ℤ) * (oddFact (N + 1) : ℤ) *
              (oddFact N : ℤ) := by rw [hrelz]
        _ ≡ (2 * N + 1 : ℤ) * ((-1 : ℤ) ^ (N / 2) * (oddFact N : ℤ)) *
              (oddFact (N + 1) : ℤ) * (oddFact N : ℤ) [ZMOD 4] :=
              ((ih.mul_left _).mul_right _).mul_right _
        _ = ((2 * N + 1 : ℤ) * (-1 : ℤ) ^ (N / 2)) *
              ((oddFact (N + 1) : ℤ) * ((oddFact N : ℤ) * (oddFact N : ℤ))) := by ring
        _ ≡ (-1 : ℤ) ^ ((N + 1) / 2) *
              ((oddFact (N + 1) : ℤ) * ((oddFact N : ℤ) * (oddFact N : ℤ))) [ZMOD 4] :=
              hsign.mul_right _
        _ = (-1 : ℤ) ^ ((N + 1) / 2) * (oddFact (N + 1) : ℤ) *
              ((oddFact N : ℤ) * (oddFact N : ℤ)) := by ring
    have hsq := hoddsq (oddFact N) (oddFact_odd N)
    calc (oddFact (2 * (N + 1)) : ℤ)
        = (oddFact (2 * (N + 1)) : ℤ) * 1 := (mul_one _).symm
      _ ≡ (oddFact (2 * (N + 1)) : ℤ) * ((oddFact N : ℤ) * (oddFact N : ℤ)) [ZMOD 4] :=
            hsq.symm.mul_left _
      _ ≡ (-1 : ℤ) ^ ((N + 1) / 2) * (oddFact (N + 1) : ℤ) *
            ((oddFact N : ℤ) * (oddFact N : ℤ)) [ZMOD 4] := hcong
      _ ≡ (-1 : ℤ) ^ ((N + 1) / 2) * (oddFact (N + 1) : ℤ) * 1 [ZMOD 4] := hsq.mul_left _
      _ = (-1 : ℤ) ^ ((N + 1) / 2) * (oddFact (N + 1) : ℤ) := mul_one _

private theorem testBit_implies_le {m r : ℕ} (h : m.testBit r = true) : r ≤ m := by
  have hlt : r < 2 ^ r := Nat.lt_two_pow_self
  have hle : 2 ^ r ≤ m := Nat.ge_two_pow_of_testBit h
  omega

private theorem isolatedHighOnes_two_mul (j : ℕ) :
    isolatedHighOnes (2 * j) = isolatedHighOnes j + j % 2 := by
  unfold isolatedHighOnes
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have h1 : (1 : ℕ) ∈ (Finset.Icc 1 (2 * j)).filter
        (fun r => (2 * j).testBit r = true ∧ (r = 1 ∨ (2 * j).testBit (r - 2) = false)) ↔
        j % 2 = 1 := by
      simp [show 1 ≤ 2 * j by omega, testBit_two_mul, Nat.testBit_zero]
    set S := (Finset.Icc 1 (2 * j)).filter
      fun r => (2 * j).testBit r = true ∧ (r = 1 ∨ (2 * j).testBit (r - 2) = false)
    set T := (Finset.Icc 1 j).filter
      fun r => j.testBit r = true ∧ (r = 1 ∨ j.testBit (r - 2) = false)
    have hbij : (S.erase 1).card = T.card := by
      refine Finset.card_bij (fun r _ => r - 1) ?_ ?_ ?_
      · intro r hr
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hr
        obtain ⟨hr1, ⟨hrlo, _⟩, htb, hcond⟩ := hr
        have hr2 : 2 ≤ r := by omega
        rw [testBit_two_mul, if_neg (by omega)] at htb
        have hle : r - 1 ≤ j := testBit_implies_le htb
        simp only [T, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, hle⟩, htb, ?_⟩
        rcases eq_or_lt_of_le hr2 with rfl | hr3
        · left; rfl
        · right
          have hfalse := hcond.resolve_left (by omega)
          rw [testBit_two_mul, if_neg (by omega),
            show r - 2 - 1 = r - 1 - 2 by omega] at hfalse
          exact hfalse
      · intro r1 hr1 r2 hr2 heq
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hr1 hr2
        omega
      · intro u hu
        simp only [T, Finset.mem_filter, Finset.mem_Icc] at hu
        obtain ⟨⟨hulo, huhi⟩, htb, hcond⟩ := hu
        refine ⟨u + 1, ?_, by omega⟩
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨by omega, ⟨by omega, by omega⟩, ?_, ?_⟩
        · simp [testBit_two_mul, htb]
        · right
          rcases eq_or_lt_of_le hulo with rfl | hu2
          · simp
          · have hf := hcond.resolve_left (by omega)
            rw [show u + 1 - 2 = u - 1 by omega, testBit_two_mul, if_neg (by omega),
              show u - 1 - 1 = u - 2 by omega]
            exact hf
    by_cases hj : j % 2 = 1
    · have hmem : 1 ∈ S := h1.mpr hj
      have hc := Finset.card_erase_add_one hmem
      omega
    · have hnot : 1 ∉ S := fun hm => hj (h1.mp hm)
      rw [Finset.erase_eq_of_notMem hnot] at hbij
      omega

private theorem isolatedHighOnes_four_mul_add_one (j : ℕ) :
    isolatedHighOnes (4 * j + 1) = isolatedHighOnes j := by
  unfold isolatedHighOnes
  have htb : ∀ k : ℕ, (4 * j + 1).testBit k =
      if k = 0 then true else if k = 1 then false else j.testBit (k - 2) := by
    intro k
    rw [show 4 * j + 1 = 2 * (2 * j) + 1 by omega]
    rcases k with _ | _ | k' <;> simp [testBit_two_mul_add_one, testBit_two_mul]
  refine Finset.card_bij (fun r _ => r - 2) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hrlo, _⟩, hbit, hcond⟩ := hr
    have hr3 : 3 ≤ r := by
      rcases r with _ | _ | _ | r'
      · omega
      · simp [htb] at hbit
      · simp [htb] at hcond
      · omega
    rw [htb, if_neg (by omega), if_neg (by omega)] at hbit
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, testBit_implies_le hbit⟩,
      hbit, ?_⟩
    rcases eq_or_lt_of_le hr3 with rfl | hr4
    · left; rfl
    · right
      have hf := hcond.resolve_left (by omega)
      rw [htb, if_neg (by omega), if_neg (by omega)] at hf
      exact hf
  · intro r1 hr1 r2 hr2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr1 hr2
    have h1 : 3 ≤ r1 := by
      rcases r1 with _ | _ | _ | _
      · omega
      · simp [htb] at hr1
      · simp [htb] at hr1
      · omega
    have h2 : 3 ≤ r2 := by
      rcases r2 with _ | _ | _ | _
      · omega
      · simp [htb] at hr2
      · simp [htb] at hr2
      · omega
    omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨hulo, huhi⟩, hbit, hcond⟩ := hu
    refine ⟨u + 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩,
      by omega⟩
    · simp [htb, hbit]
    · right
      rcases eq_or_lt_of_le hulo with rfl | hu2
      · simp [htb]
      · have hf := hcond.resolve_left (by omega)
        rw [Nat.add_sub_cancel, htb, if_neg (by omega), if_neg (by omega)]
        exact hf

private theorem choose_three_mul_mod_four {m : ℕ} (hm : IsFibbinary m) :
    (Nat.choose (3 * m) m : ℤ) ≡ (-1 : ℤ) ^ (isolatedHighOnes m + m % 2) [ZMOD 4] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd_rel : ∀ k : ℕ, IsFibbinary k →
      (Nat.choose (3 * k) k : ℤ) * (oddFact k : ℤ) * (oddFact (2 * k) : ℤ) =
        (oddFact (3 * k) : ℤ) := by
    intro k hk
    have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    rw [show 3 * k - k = 2 * k by omega] at hch
    have hv0 : padicValNat 2 (Nat.choose (3 * k) k) = 0 := by
      have ho := (isFibbinary_tfae k).2.2.mp hk
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at ho
      exact padicValNat.eq_zero_of_not_dvd ho
    have hvk : padicValNat 2 (3 * k).factorial =
        padicValNat 2 k.factorial + padicValNat 2 (2 * k).factorial := by
      have hv := congr_arg (padicValNat 2) hch.symm
      have hcne : Nat.choose (3 * k) k ≠ 0 := ne_of_gt (Nat.choose_pos (by omega))
      rw [padicValNat.mul (Nat.mul_ne_zero hcne (Nat.factorial_ne_zero _))
            (Nat.factorial_ne_zero _),
        padicValNat.mul hcne (Nat.factorial_ne_zero _),
        hv0, zero_add] at hv
      exact hv
    rw [fact_eq_pow_mul_oddFact k, fact_eq_pow_mul_oddFact (2 * k),
      fact_eq_pow_mul_oddFact (3 * k), hvk, pow_add] at hch
    have hmul : 2 ^ (padicValNat 2 k.factorial + padicValNat 2 (2 * k).factorial) *
        (Nat.choose (3 * k) k * oddFact k * oddFact (2 * k)) =
        2 ^ (padicValNat 2 k.factorial + padicValNat 2 (2 * k).factorial) *
        oddFact (3 * k) := by
      rw [pow_add]
      linarith
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul
  have hcancel_odd : ∀ {a b : ℤ} {u : ℕ}, Odd u →
      a * (u : ℤ) ≡ b * (u : ℤ) [ZMOD 4] → a ≡ b [ZMOD 4] := by
    rintro a b u ⟨q, rfl⟩ h
    have hsq : ((2 * q + 1 : ℕ) : ℤ) * ((2 * q + 1 : ℕ) : ℤ) ≡ 1 [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(q : ℤ) * ((q : ℤ) + 1), ?_⟩
      push_cast
      ring
    calc a = a * 1 := (mul_one a).symm
      _ ≡ a * (((2 * q + 1 : ℕ) : ℤ) * ((2 * q + 1 : ℕ) : ℤ)) [ZMOD 4] := hsq.symm.mul_left a
      _ = (a * ((2 * q + 1 : ℕ) : ℤ)) * ((2 * q + 1 : ℕ) : ℤ) := by ring
      _ ≡ (b * ((2 * q + 1 : ℕ) : ℤ)) * ((2 * q + 1 : ℕ) : ℤ) [ZMOD 4] := h.mul_right _
      _ = b * (((2 * q + 1 : ℕ) : ℤ) * ((2 * q + 1 : ℕ) : ℤ)) := by ring
      _ ≡ b * 1 [ZMOD 4] := hsq.mul_left b
      _ = b := mul_one b
  have hneg1_even : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
    intro a b hab
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hab, pow_add, pow_add,
      pow_mul, pow_mul]
    norm_num
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [isolatedHighOnes]
    · rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨t, rfl⟩
      · rw [show j + j = 2 * j by omega] at hm ⊢
        have hj : IsFibbinary j := (isFibbinary_two_mul_iff j).mp hm
        have hrel2 := hodd_rel (2 * j) hm
        have hrel1 := hodd_rel j hj
        have hstep : (Nat.choose (3 * (2 * j)) (2 * j) : ℤ) ≡
            (Nat.choose (3 * j) j : ℤ) [ZMOD 4] := by
          refine hcancel_odd (oddFact_odd (2 * j)) (hcancel_odd (oddFact_odd j) ?_)
          have h6 : (oddFact (3 * (2 * j)) : ℤ) ≡
              (-1 : ℤ) ^ (3 * j / 2) * (oddFact (3 * j) : ℤ) [ZMOD 4] := by
            simpa [show 2 * (3 * j) = 3 * (2 * j) by ring] using oddFact_two_mul (3 * j)
          have h2 := oddFact_two_mul j
          have h4 : (oddFact (2 * (2 * j)) : ℤ) ≡
              (-1 : ℤ) ^ j * (oddFact (2 * j) : ℤ) [ZMOD 4] := by
            simpa [Nat.mul_div_cancel_left j (show 0 < 2 by omega)] using oddFact_two_mul (2 * j)
          have hmul_lhs : (Nat.choose (3 * (2 * j)) (2 * j) : ℤ) *
              (oddFact (2 * j) : ℤ) * (oddFact (2 * (2 * j)) : ℤ) ≡
              (Nat.choose (3 * (2 * j)) (2 * j) : ℤ) *
                ((-1 : ℤ) ^ (j / 2 + j) * ((oddFact j : ℤ) * (oddFact (2 * j) : ℤ))) [ZMOD 4] := by
            calc (Nat.choose (3 * (2 * j)) (2 * j) : ℤ) *
                    (oddFact (2 * j) : ℤ) * (oddFact (2 * (2 * j)) : ℤ)
                ≡ (Nat.choose (3 * (2 * j)) (2 * j) : ℤ) *
                    ((-1 : ℤ) ^ (j / 2) * (oddFact j : ℤ)) *
                    ((-1 : ℤ) ^ j * (oddFact (2 * j) : ℤ)) [ZMOD 4] :=
                    (h2.mul_left _).mul h4
              _ = _ := by rw [pow_add]; ring
          have hsgn : (-1 : ℤ) ^ (j / 2 + j) = (-1 : ℤ) ^ (3 * j / 2) :=
            hneg1_even _ _ (by
              have h32 : 3 * j / 2 = j + j / 2 := by omega
              omega)
          have hcomb : (Nat.choose (3 * (2 * j)) (2 * j) : ℤ) * (oddFact j : ℤ) *
              (oddFact (2 * j) : ℤ) * (-1 : ℤ) ^ (3 * j / 2) ≡
              (Nat.choose (3 * j) j : ℤ) * (oddFact j : ℤ) * (oddFact (2 * j) : ℤ) *
              (-1 : ℤ) ^ (3 * j / 2) [ZMOD 4] := by
            calc (Nat.choose (3 * (2 * j)) (2 * j) : ℤ) * (oddFact j : ℤ) *
                    (oddFact (2 * j) : ℤ) * (-1 : ℤ) ^ (3 * j / 2)
                = (Nat.choose (3 * (2 * j)) (2 * j) : ℤ) *
                    ((-1 : ℤ) ^ (j / 2 + j) * ((oddFact j : ℤ) * (oddFact (2 * j) : ℤ))) := by
                    rw [hsgn]; ring
              _ ≡ (oddFact (3 * (2 * j)) : ℤ) [ZMOD 4] := by rw [← hrel2]; exact hmul_lhs.symm
              _ ≡ (-1 : ℤ) ^ (3 * j / 2) * (oddFact (3 * j) : ℤ) [ZMOD 4] := h6
              _ = (Nat.choose (3 * j) j : ℤ) * (oddFact j : ℤ) * (oddFact (2 * j) : ℤ) *
                    (-1 : ℤ) ^ (3 * j / 2) := by rw [← hrel1]; ring
          have hsq : (-1 : ℤ) ^ (3 * j / 2) * (-1 : ℤ) ^ (3 * j / 2) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hc' := hcomb.mul_right ((-1 : ℤ) ^ (3 * j / 2))
          rwa [mul_assoc _ _ ((-1 : ℤ) ^ (3 * j / 2)), hsq, mul_one,
            mul_assoc _ _ ((-1 : ℤ) ^ (3 * j / 2)), hsq, mul_one,
            mul_right_comm _ (oddFact j : ℤ) _,
            mul_right_comm _ (oddFact j : ℤ) _] at hc'
        refine hstep.trans ((ih j (by omega) hj).trans ?_)
        rw [isolatedHighOnes_two_mul, Nat.mul_mod_right, add_zero]
      · rcases Nat.even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show 2 * (j + j) + 1 = 4 * j + 1 by omega] at hm ⊢
          have hj : IsFibbinary j := (isFibbinary_four_mul_add_one_iff j).mp hm
          have hrel4 := hodd_rel (4 * j + 1) hm
          have hrel1 := hodd_rel j hj
          have h12 : (oddFact (3 * (4 * j + 1)) : ℤ) ≡
              (-1 : ℤ) ^ (1 + 3 * j + j + 3 * j / 2) * (oddFact (3 * j) : ℤ) [ZMOD 4] := by
            have ha : (oddFact (3 * (4 * j + 1)) : ℤ) ≡
                (12 * j + 3 : ℤ) * (oddFact (2 * (6 * j + 1)) : ℤ) [ZMOD 4] := by
              simpa [show 2 * (6 * j + 1) + 1 = 3 * (4 * j + 1) by omega,
                show (2 * (6 * j + 1) + 1 : ℤ) = 12 * j + 3 by ring] using
                oddFact_two_mul_add_one (6 * j + 1)
            have hb := oddFact_two_mul (6 * j + 1)
            have hc := oddFact_two_mul_add_one (3 * j)
            have hd := oddFact_two_mul (3 * j)
            have hc12 : (12 * j + 3 : ℤ) ≡ (-1 : ℤ) [ZMOD 4] := by
              rw [Int.modEq_iff_dvd]; refine ⟨-(3 * (j : ℤ) + 1), by ring⟩
            have hc6 : (2 * (3 * j) + 1 : ℤ) ≡ (-1 : ℤ) ^ j [ZMOD 4] := by
              rcases Nat.even_or_odd j with ⟨q, rfl⟩ | ⟨q, rfl⟩
              · rw [show (-1 : ℤ) ^ (q + q) = 1 from hneg1_even _ 0 (by omega), Int.modEq_iff_dvd]
                refine ⟨-(3 * (q : ℤ)), by push_cast; ring⟩
              · rw [show (-1 : ℤ) ^ (2 * q + 1) = -1 from hneg1_even _ 1 (by omega),
                  Int.modEq_iff_dvd]
                refine ⟨-(3 * (q : ℤ) + 2), by push_cast; ring⟩
            rw [show (6 * j + 1) / 2 = 3 * j by omega] at hb
            calc (oddFact (3 * (4 * j + 1)) : ℤ)
                ≡ (12 * j + 3 : ℤ) * (oddFact (2 * (6 * j + 1)) : ℤ) [ZMOD 4] := ha
              _ ≡ (-1 : ℤ) * ((-1 : ℤ) ^ (3 * j) * (oddFact (2 * (3 * j) + 1) : ℤ)) [ZMOD 4] :=
                    by simpa [show 6 * j + 1 = 2 * (3 * j) + 1 by omega] using hc12.mul hb
              _ ≡ (-1 : ℤ) * ((-1 : ℤ) ^ (3 * j) *
                    ((-1 : ℤ) ^ j * ((-1 : ℤ) ^ (3 * j / 2) * (oddFact (3 * j) : ℤ)))) [ZMOD 4] :=
                    ((hc.trans (hc6.mul hd)).mul_left _).mul_left _
              _ = (-1 : ℤ) ^ (1 + 3 * j + j + 3 * j / 2) * (oddFact (3 * j) : ℤ) := by
                    simp only [pow_add, pow_one]; ring
          have h41 : (oddFact (4 * j + 1) : ℤ) ≡
              (-1 : ℤ) ^ j * (oddFact (2 * j) : ℤ) [ZMOD 4] := by
            have ha := oddFact_two_mul_add_one (2 * j)
            have hb := oddFact_two_mul (2 * j)
            have hc4 : (2 * (2 * j) + 1 : ℤ) ≡ 1 [ZMOD 4] := by
              rw [Int.modEq_iff_dvd]; refine ⟨-(j : ℤ), by ring⟩
            rw [show 2 * j / 2 = j by omega] at hb
            simpa [show 2 * (2 * j) + 1 = 4 * j + 1 by omega] using ha.trans (hc4.mul hb)
          have h82 : (oddFact (2 * (4 * j + 1)) : ℤ) ≡
              (-1 : ℤ) ^ (j + j / 2) * (oddFact j : ℤ) [ZMOD 4] := by
            have ha := oddFact_two_mul (4 * j + 1)
            rw [show (4 * j + 1) / 2 = 2 * j by omega,
              show (-1 : ℤ) ^ (2 * j) = 1 from hneg1_even _ 0 (by omega), one_mul] at ha
            exact ha.trans (h41.trans (by
              simpa [pow_add, mul_assoc] using (oddFact_two_mul j).mul_left ((-1 : ℤ) ^ j)))
          have hstep : (Nat.choose (3 * (4 * j + 1)) (4 * j + 1) : ℤ) ≡
              (-1 : ℤ) ^ (j + 1) * (Nat.choose (3 * j) j : ℤ) [ZMOD 4] := by
            refine hcancel_odd (oddFact_odd (2 * j)) (hcancel_odd (oddFact_odd j) ?_)
            have hlhs : (oddFact (3 * (4 * j + 1)) : ℤ) ≡
                (Nat.choose (3 * (4 * j + 1)) (4 * j + 1) : ℤ) *
                  ((-1 : ℤ) ^ (2 * j + j / 2) * ((oddFact j : ℤ) * (oddFact (2 * j) : ℤ)))
                  [ZMOD 4] := by
              rw [← hrel4]
              calc (Nat.choose (3 * (4 * j + 1)) (4 * j + 1) : ℤ) *
                      (oddFact (4 * j + 1) : ℤ) * (oddFact (2 * (4 * j + 1)) : ℤ)
                  ≡ (Nat.choose (3 * (4 * j + 1)) (4 * j + 1) : ℤ) *
                      ((-1 : ℤ) ^ j * (oddFact (2 * j) : ℤ)) *
                      ((-1 : ℤ) ^ (j + j / 2) * (oddFact j : ℤ)) [ZMOD 4] :=
                      (h41.mul_left _).mul h82
                _ = _ := by rw [show 2 * j + j / 2 = j + (j + j / 2) by omega, pow_add]; ring
            have hcomb := (hlhs.symm.trans h12).mul_right ((-1 : ℤ) ^ (2 * j + j / 2))
            have hsq : (-1 : ℤ) ^ (2 * j + j / 2) * (-1 : ℤ) ^ (2 * j + j / 2) = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            have hsgn : (-1 : ℤ) ^ (1 + 3 * j + j + 3 * j / 2) * (-1 : ℤ) ^ (2 * j + j / 2) =
                (-1 : ℤ) ^ (j + 1) := by
              rw [← pow_add]
              refine hneg1_even _ _ ?_
              have h32 : 3 * j / 2 = j + j / 2 := by omega
              omega
            rw [← hrel1] at hcomb
            rw [mul_right_comm _ (oddFact (2 * j) : ℤ) _,
              mul_right_comm _ (oddFact (2 * j) : ℤ) _]
            calc (Nat.choose (3 * (4 * j + 1)) (4 * j + 1) : ℤ) * (oddFact j : ℤ) *
                    (oddFact (2 * j) : ℤ)
                = (Nat.choose (3 * (4 * j + 1)) (4 * j + 1) : ℤ) *
                    ((-1 : ℤ) ^ (2 * j + j / 2) * ((oddFact j : ℤ) * (oddFact (2 * j) : ℤ))) *
                    (-1 : ℤ) ^ (2 * j + j / 2) := by
                    calc (Nat.choose (3 * (4 * j + 1)) (4 * j + 1) : ℤ) *
                            (oddFact j : ℤ) * (oddFact (2 * j) : ℤ)
                        = (Nat.choose (3 * (4 * j + 1)) (4 * j + 1) : ℤ) *
                            ((oddFact j : ℤ) * (oddFact (2 * j) : ℤ)) *
                            ((-1 : ℤ) ^ (2 * j + j / 2) * (-1 : ℤ) ^ (2 * j + j / 2)) := by
                            rw [hsq, mul_one]; ring
                      _ = _ := by ring
              _ ≡ (-1 : ℤ) ^ (1 + 3 * j + j + 3 * j / 2) *
                    ((Nat.choose (3 * j) j : ℤ) * (oddFact j : ℤ) * (oddFact (2 * j) : ℤ)) *
                    (-1 : ℤ) ^ (2 * j + j / 2) [ZMOD 4] := hcomb
              _ = (-1 : ℤ) ^ (j + 1) * (Nat.choose (3 * j) j : ℤ) * (oddFact j : ℤ) *
                    (oddFact (2 * j) : ℤ) := by
                    calc (-1 : ℤ) ^ (1 + 3 * j + j + 3 * j / 2) *
                            ((Nat.choose (3 * j) j : ℤ) * (oddFact j : ℤ) *
                              (oddFact (2 * j) : ℤ)) *
                            (-1 : ℤ) ^ (2 * j + j / 2)
                        = ((-1 : ℤ) ^ (1 + 3 * j + j + 3 * j / 2) *
                            (-1 : ℤ) ^ (2 * j + j / 2)) *
                            (Nat.choose (3 * j) j : ℤ) * (oddFact j : ℤ) *
                            (oddFact (2 * j) : ℤ) := by ring
                      _ = _ := by rw [hsgn]
          refine hstep.trans (((ih j (by omega) hj).mul_left _).trans ?_)
          rw [← pow_add, isolatedHighOnes_four_mul_add_one,
            show (4 * j + 1) % 2 = 1 by omega,
            hneg1_even (j + 1 + (isolatedHighOnes j + j % 2)) (isolatedHighOnes j + 1) (by omega)]
        · rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega] at hm
          exact absurd hm (not_isFibbinary_four_mul_add_three j)

/-- Exact mod-`4` Fibbinary sign law refining Paul D. Hanna's parity conjecture on OEIS A385912:
for every Fibbinary integer `m`, `a(2m + 1) = (-1)^{isolatedHighOnes(m)} (mod 4)`. -/
theorem oeisA385912_fibbinary_mod_four {m : ℕ} (hm : IsFibbinary m) :
    (oeisA385912 (2 * m + 1) : ℤ) ≡ (-1 : ℤ) ^ isolatedHighOnes m [ZMOD 4] := by
  have hm4 : (oeisA385912 (2 * m + 1) : ℤ) ≡ (Nat.choose (6 * m + 1) (2 * m) : ℤ) [ZMOD 4] := by
    have h := oeisA385912_mod_four_eq_choose (2 * m + 1) (by omega)
    rw [show 3 * (2 * m + 1) - 2 = 6 * m + 1 by omega,
      show 2 * m + 1 - 1 = 2 * m by omega] at h
    exact_mod_cast h
  have habs : (4 * m + 1) * Nat.choose (6 * m + 1) (2 * m) =
      (6 * m + 1) * Nat.choose (6 * m) (2 * m) := by
    have h := Nat.add_one_mul_choose_eq (6 * m) (4 * m)
    have hc1 : Nat.choose (6 * m + 1) (4 * m + 1) = Nat.choose (6 * m + 1) (2 * m) := by
      rw [← Nat.choose_symm (show 2 * m ≤ 6 * m + 1 by omega),
        show 6 * m + 1 - 2 * m = 4 * m + 1 by omega]
    have hc2 : Nat.choose (6 * m) (4 * m) = Nat.choose (6 * m) (2 * m) := by
      rw [← Nat.choose_symm (show 2 * m ≤ 6 * m by omega), show 6 * m - 2 * m = 4 * m by omega]
    rw [hc1, hc2] at h
    linarith
  have h4m1 : (4 * m + 1 : ℤ) ≡ 1 [ZMOD 4] := by
    rw [Int.modEq_iff_dvd]; refine ⟨-(m : ℤ), by ring⟩
  have h6m1 : (6 * m + 1 : ℤ) ≡ (-1 : ℤ) ^ (m % 2) [ZMOD 4] := by
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show (q + q) % 2 = 0 by omega, pow_zero, Int.modEq_iff_dvd]
      refine ⟨-(3 * (q : ℤ)), by push_cast; ring⟩
    · rw [show (2 * q + 1) % 2 = 1 by omega, pow_one, Int.modEq_iff_dvd]
      refine ⟨-(3 * (q : ℤ) + 2), by push_cast; ring⟩
  have h2m : IsFibbinary (2 * m) := (isFibbinary_two_mul_iff m).mpr hm
  have hch6 : (Nat.choose (6 * m) (2 * m) : ℤ) ≡
      (-1 : ℤ) ^ (isolatedHighOnes m + m % 2) [ZMOD 4] := by
    have h := choose_three_mul_mod_four h2m
    rwa [show 3 * (2 * m) = 6 * m by omega, isolatedHighOnes_two_mul,
      Nat.mul_mod_right, add_zero] at h
  have habsz : (4 * m + 1 : ℤ) * (Nat.choose (6 * m + 1) (2 * m) : ℤ) =
      (6 * m + 1 : ℤ) * (Nat.choose (6 * m) (2 * m) : ℤ) := by exact_mod_cast habs
  have hsq : (-1 : ℤ) ^ (m % 2) * (-1 : ℤ) ^ (m % 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  refine hm4.trans ?_
  calc (Nat.choose (6 * m + 1) (2 * m) : ℤ)
      = 1 * (Nat.choose (6 * m + 1) (2 * m) : ℤ) := (one_mul _).symm
    _ ≡ (4 * m + 1 : ℤ) * (Nat.choose (6 * m + 1) (2 * m) : ℤ) [ZMOD 4] :=
          h4m1.symm.mul_right _
    _ = (6 * m + 1 : ℤ) * (Nat.choose (6 * m) (2 * m) : ℤ) := habsz
    _ ≡ (-1 : ℤ) ^ (m % 2) * (-1 : ℤ) ^ (isolatedHighOnes m + m % 2) [ZMOD 4] := h6m1.mul hch6
    _ = (-1 : ℤ) ^ isolatedHighOnes m := by
          rw [pow_add]
          calc (-1 : ℤ) ^ (m % 2) *
                  ((-1 : ℤ) ^ isolatedHighOnes m * (-1 : ℤ) ^ (m % 2))
              = (-1 : ℤ) ^ isolatedHighOnes m *
                  ((-1 : ℤ) ^ (m % 2) * (-1 : ℤ) ^ (m % 2)) := by ring
            _ = (-1 : ℤ) ^ isolatedHighOnes m := by rw [hsq, mul_one]

/-! ## Section 5: Mod-3 conjectures (C.2)-(C.3), mod-9 splitting, mod-72 law, and mod-12 image -/

/-- A natural number `s` is a sum of two distinct powers of `3` (OEIS A038464:
`4, 10, 12, 28, 30, 36, 82, 84, 90, 108, ...`). -/
def IsSumTwoDistinctPow3 (s : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ s = 3 ^ i + 3 ^ j

/-- The canonical strictly increasing `1`-indexed enumeration of sums of two distinct powers of `3`
(OEIS A038464, offset `1`). -/
noncomputable def sumTwoDistinctPow3Seq (k : ℕ) : ℕ :=
  Nat.nth IsSumTwoDistinctPow3 (k - 1)

private theorem choose_three_m_sub_one_eq_two_mul (m : ℕ) (hm : 1 ≤ m) :
    Nat.choose (3 * m - 1) m = 2 * Nat.choose (3 * m - 1) (m - 1) := by
  have h := (Nat.choose_succ_right_eq (3 * m - 1) (m - 1)).symm
  rw [show m - 1 + 1 = m by omega, show 3 * m - 1 - (m - 1) = 2 * m by omega] at h
  have h' : m * Nat.choose (3 * m - 1) m = m * (2 * Nat.choose (3 * m - 1) (m - 1)) := by linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) h'

private theorem oeisA385912_succ_mod_nine (m : ℕ) (hm : 1 ≤ m) :
    (oeisA385912 (m + 1) : ℤ) ≡ -(Nat.choose (3 * m - 1) (m - 1) : ℤ) [ZMOD 9] := by
  have hcf := (oeisA385912_closed_forms (m + 1) (by omega)).2.2.1
  rw [show 3 * (m + 1) - 4 = 3 * m - 1 by omega, show m + 1 - 1 = m by omega,
    show m + 1 - 2 = m - 1 by omega, choose_three_m_sub_one_eq_two_mul m hm] at hcf
  rw [hcf, Int.modEq_iff_dvd]
  refine ⟨-((Nat.choose (3 * m - 1) (m - 1) : ℤ) +
    ((if 3 ≤ m + 1 then Nat.choose (3 * m - 1) (m + 1 - 3) else 0 : ℕ) : ℤ)), ?_⟩
  push_cast
  ring

private theorem oeisA385912_succ_mod_three (m : ℕ) (hm : 1 ≤ m) :
    oeisA385912 (m + 1) % 3 = (3 - Nat.choose (3 * m - 1) (m - 1) % 3) % 3 := by
  have h9 := Int.ModEq.of_dvd (show (3 : ℤ) ∣ 9 by norm_num) (oeisA385912_succ_mod_nine m hm)
  rw [Int.modEq_iff_dvd] at h9
  rcases h9 with ⟨q, hq⟩
  omega

private theorem choose_three_mul_mod_three (q : ℕ) (hq : 1 ≤ q) :
    Nat.choose (3 * q) q % 3 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have hluc :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 3 * q) (k := q) (p := 3)
    change Nat.choose (3 * q) q % 3 =
      (Nat.choose (3 * q % 3) (q % 3) * Nat.choose (3 * q / 3) (q / 3)) % 3 at hluc
    rw [Nat.mul_mod_right, Nat.mul_div_cancel_left q (by omega)] at hluc
    by_cases hq3 : q % 3 = 0
    · have hq_eq : q = 3 * (q / 3) := by omega
      have hsub := ih (q / 3) (by omega) (by omega)
      have hceq : Nat.choose q (q / 3) = Nat.choose (3 * (q / 3)) (q / 3) :=
        congrArg (fun x => Nat.choose x (q / 3)) hq_eq
      rw [hluc, hq3, Nat.choose_zero_right, one_mul, hceq, hsub]
    · have hch0 : Nat.choose 0 (q % 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hluc, hch0, zero_mul, Nat.zero_mod]

private theorem choose_three_q_add_one_mod_three (q : ℕ) :
    Nat.choose (3 * q + 1) q % 3 =
      @ite _ (∃ t : ℕ, 2 * q + 1 = 3 ^ t) (Classical.propDecidable _) 1 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases eq_or_ne q 0 with rfl | hq0
    · have hex : ∃ t : ℕ, 2 * 0 + 1 = 3 ^ t := ⟨0, by norm_num⟩
      rw [if_pos hex]; norm_num
    · have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := 3 * q + 1) (k := q) (p := 3)
      change Nat.choose (3 * q + 1) q % 3 =
        (Nat.choose ((3 * q + 1) % 3) (q % 3) * Nat.choose ((3 * q + 1) / 3) (q / 3)) % 3 at hluc
      rw [show (3 * q + 1) % 3 = 1 by omega, show (3 * q + 1) / 3 = q by omega] at hluc
      have hrem : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hrem with hr | hr | hr
      · have hq_eq : q = 3 * (q / 3) := by omega
        rw [hluc, hr, Nat.choose_zero_right, one_mul]
        have hz : Nat.choose q (q / 3) % 3 = 0 := by
          rw [congrArg (fun x => Nat.choose x (q / 3)) hq_eq]
          exact choose_three_mul_mod_three (q / 3) (by omega)
        rw [hz, if_neg]
        rintro ⟨t, ht⟩
        rcases t with _ | t'
        · omega
        · have : (2 * q + 1) % 3 = 3 ^ (t' + 1) % 3 := congr_arg (· % 3) ht
          rw [pow_succ] at this
          omega
      · set s := q / 3
        have hq_eq : q = 3 * s + 1 := by omega
        rw [hluc, hr, Nat.choose_self, one_mul, hq_eq, ih s (by omega)]
        have hiff : (∃ t : ℕ, 2 * s + 1 = 3 ^ t) ↔ (∃ t : ℕ, 2 * (3 * s + 1) + 1 = 3 ^ t) := by
          constructor
          · rintro ⟨t, ht⟩
            exact ⟨t + 1, by rw [pow_succ']; linarith⟩
          · rintro ⟨t, ht⟩
            rcases t with _ | t'
            · omega
            · refine ⟨t', ?_⟩
              rw [pow_succ'] at ht
              omega
        by_cases hs : ∃ t : ℕ, 2 * s + 1 = 3 ^ t
        · rw [if_pos hs, if_pos (hiff.mp hs)]
        · rw [if_neg hs, if_neg (mt hiff.mpr hs)]
      · rw [hluc, hr, show Nat.choose 1 2 = 0 by norm_num, zero_mul, Nat.zero_mod, if_neg]
        rintro ⟨t, ht⟩
        rcases t with _ | t'
        · omega
        · have : (2 * q + 1) % 3 = 3 ^ (t' + 1) % 3 := congr_arg (· % 3) ht
          rw [pow_succ] at this
          omega

private theorem pow3_add_unique {k i j : ℕ} (hij : i < j) : 2 * 3 ^ k ≠ 3 ^ i + 3 ^ j := by
  intro heq
  induction k generalizing i j with
  | zero =>
    have hj1 : 1 ≤ j := by omega
    have h3j : 3 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hj1)
    have h3i : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by omega)
    rw [pow_zero] at heq
    omega
  | succ k ih =>
    rcases i with _ | i'
    · rcases j with _ | j'
      · omega
      · have hmod := congr_arg (· % 3) heq
        rw [pow_succ', pow_zero, pow_succ'] at hmod
        omega
    · rcases j with _ | j'
      · omega
      · rw [pow_succ', pow_succ', pow_succ'] at heq
        exact ih (show i' < j' by omega) (by omega)

private theorem choose_three_m_sub_one_mod_three (m : ℕ) (hm : 1 ≤ m) :
    Nat.choose (3 * m - 1) (m - 1) % 3 =
      @ite _ (∃ k : ℕ, m = 3 ^ k) (Classical.propDecidable _) 1
        (@ite _ (∃ i j : ℕ, i < j ∧ 2 * m = 3 ^ i + 3 ^ j) (Classical.propDecidable _) 2 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 3 * m - 1) (k := m - 1) (p := 3)
    change Nat.choose (3 * m - 1) (m - 1) % 3 =
      (Nat.choose ((3 * m - 1) % 3) ((m - 1) % 3) *
        Nat.choose ((3 * m - 1) / 3) ((m - 1) / 3)) % 3 at hluc
    rw [show (3 * m - 1) % 3 = 2 by omega, show (3 * m - 1) / 3 = m - 1 by omega] at hluc
    have hrem : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · set q := m / 3
      have hm_eq : m = 3 * q := by omega
      have hq1 : 1 ≤ q := by omega
      rw [hluc, show (m - 1) % 3 = 2 by omega, show (m - 1) / 3 = q - 1 by omega,
        Nat.choose_self, one_mul, show m - 1 = 3 * q - 1 by omega, ih q (by omega) hq1]
      have hiff1 : (∃ k : ℕ, q = 3 ^ k) ↔ (∃ k : ℕ, m = 3 ^ k) := by
        rw [hm_eq]
        constructor
        · rintro ⟨k, hqk⟩; exact ⟨k + 1, by rw [hqk, ← pow_succ']⟩
        · rintro ⟨k, hk⟩
          rcases k with _ | k'
          · omega
          · rw [pow_succ'] at hk; exact ⟨k', by omega⟩
      have hiff2 : (∃ i j : ℕ, i < j ∧ 2 * q = 3 ^ i + 3 ^ j) ↔
          (∃ i j : ℕ, i < j ∧ 2 * m = 3 ^ i + 3 ^ j) := by
        rw [hm_eq]
        constructor
        · rintro ⟨i, j, hij, h⟩
          exact ⟨i + 1, j + 1, by omega, by rw [pow_succ', pow_succ']; linarith⟩
        · rintro ⟨i, j, hij, h⟩
          rcases i with _ | i'
          · rcases j with _ | j'
            · omega
            · rw [pow_zero, pow_succ'] at h; omega
          · rcases j with _ | j'
            · omega
            · rw [pow_succ', pow_succ'] at h
              exact ⟨i', j', by omega, by omega⟩
      by_cases h1 : ∃ k : ℕ, q = 3 ^ k
      · rw [if_pos h1, if_pos (hiff1.mp h1)]
      · rw [if_neg h1, if_neg (mt hiff1.mpr h1)]
        by_cases h2 : ∃ i j : ℕ, i < j ∧ 2 * q = 3 ^ i + 3 ^ j
        · rw [if_pos h2, if_pos (hiff2.mp h2)]
        · rw [if_neg h2, if_neg (mt hiff2.mpr h2)]
    · set q := m / 3
      have hm_eq : m = 3 * q + 1 := by omega
      rw [hluc, show (m - 1) % 3 = 0 by omega, show (m - 1) / 3 = q by omega,
        Nat.choose_zero_right, one_mul, show m - 1 = 3 * q by omega]
      rcases eq_or_ne q 0 with hq0 | hq0
      · have hex : ∃ k : ℕ, m = 3 ^ k := ⟨0, by omega⟩
        rw [hq0, if_pos hex]; norm_num
      · rw [choose_three_mul_mod_three q (by omega), if_neg, if_neg]
        · rintro ⟨i, j, hij, h⟩
          rcases i with _ | i'
          · rcases j with _ | j'
            · omega
            · rw [pow_zero, pow_succ'] at h; omega
          · rcases j with _ | j'
            · omega
            · rw [pow_succ', pow_succ'] at h; omega
        · rintro ⟨k, hk⟩
          rcases k with _ | k'
          · omega
          · rw [pow_succ'] at hk; omega
    · set q := m / 3
      have hm_eq : m = 3 * q + 2 := by omega
      rw [hluc, show (m - 1) % 3 = 1 by omega, show (m - 1) / 3 = q by omega,
        show Nat.choose 2 1 = 2 by norm_num, show m - 1 = 3 * q + 1 by omega,
        Nat.mul_mod, choose_three_q_add_one_mod_three q]
      have hnot1 : ¬ ∃ k : ℕ, m = 3 ^ k := by
        rintro ⟨k, hk⟩
        rcases k with _ | k'
        · omega
        · rw [pow_succ'] at hk; omega
      rw [if_neg hnot1]
      have hiff : (∃ t : ℕ, 2 * q + 1 = 3 ^ t) ↔
          (∃ i j : ℕ, i < j ∧ 2 * m = 3 ^ i + 3 ^ j) := by
        constructor
        · rintro ⟨t, ht⟩
          exact ⟨0, t + 1, by omega, by rw [pow_zero, pow_succ']; omega⟩
        · rintro ⟨i, j, hij, h⟩
          rcases i with _ | i'
          · rcases j with _ | j'
            · omega
            · rw [pow_zero, pow_succ'] at h
              exact ⟨j', by omega⟩
          · rcases j with _ | j'
            · omega
            · rw [pow_succ', pow_succ'] at h; omega
      by_cases ht : ∃ t : ℕ, 2 * q + 1 = 3 ^ t
      · rw [if_pos ht, if_pos (hiff.mp ht)]
      · rw [if_neg ht, if_neg (mt hiff.mpr ht)]

/-- Complete unsigned mod-`3` classification of OEIS A385912 (resolving Paul D. Hanna's second and
third conjectures with residue classes `1` and `2` swapped for the unsigned sequence `a(n)`): for
every `n >= 1`, `a(n) mod 3 = 2` iff `n = 3^k + 1` for some `k >= 0`, `a(n) mod 3 = 1` iff `n = 1`
or `2 * (n - 1) = 3^i + 3^j` with `0 <= i < j`, and `3 | a(n)` in all remaining cases. -/
theorem oeisA385912_mod_three_classification {n : ℕ} (hn : 1 ≤ n) :
    (oeisA385912 n % 3 = 2 ↔ ∃ k : ℕ, n = 3 ^ k + 1) ∧
      (oeisA385912 n % 3 = 1 ↔ n = 1 ∨ ∃ i j : ℕ, i < j ∧ 2 * (n - 1) = 3 ^ i + 3 ^ j) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have ha1 : oeisA385912 1 = 1 := by simp [oeisA385912]
    rw [ha1]
    refine ⟨⟨by omega, fun ⟨k, hk⟩ => by have := Nat.one_le_pow k 3 (by omega); omega⟩, ?_⟩
    simp
  · set m := n - 1
    have hn_eq : n = m + 1 := by omega
    have hm1 : 1 ≤ m := by omega
    rw [hn_eq, oeisA385912_succ_mod_three m hm1, choose_three_m_sub_one_mod_three m hm1]
    by_cases h1 : ∃ k : ℕ, m = 3 ^ k
    · rcases h1 with ⟨k, hk⟩
      have hnot2 : ¬ ∃ i j : ℕ, i < j ∧ 2 * m = 3 ^ i + 3 ^ j := by
        rintro ⟨i, j, hij, h⟩
        exact pow3_add_unique hij (by rw [← hk]; exact h)
      rw [if_pos ⟨k, hk⟩]
      refine ⟨⟨fun _ => ⟨k, by omega⟩, fun _ => by omega⟩,
        ⟨by omega, fun hor => ?_⟩⟩
      rcases hor with hbad | h2
      · omega
      · exact absurd h2 hnot2
    · rw [if_neg h1]
      by_cases h2 : ∃ i j : ℕ, i < j ∧ 2 * m = 3 ^ i + 3 ^ j
      · rw [if_pos h2]
        exact ⟨⟨by omega, fun ⟨k, hk⟩ => absurd ⟨k, by omega⟩ h1⟩,
          ⟨fun _ => Or.inr h2, fun _ => by omega⟩⟩
      · rw [if_neg h2]
        refine ⟨⟨by omega, fun ⟨k, hk⟩ => absurd ⟨k, by omega⟩ h1⟩, ⟨by omega, fun hor => ?_⟩⟩
        rcases hor with hbad | h2'
        · omega
        · exact absurd h2' h2

private theorem infinite_isSumTwoDistinctPow3 : {s : ℕ | IsSumTwoDistinctPow3 s}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 1 + 3 ^ (k + 1)) ?_ ?_
  · intro a b hab
    dsimp only at hab
    have h : 3 ^ (a + 1) = 3 ^ (b + 1) := by omega
    have h2 := Nat.pow_right_injective (by omega) h
    omega
  · intro k
    exact ⟨0, k + 1, by omega, by simp⟩

/-- Sequence-indexed formulation of the `a(n) mod 3 = 1` locus in terms of the canonical `1`-indexed
OEIS A038464 sequence `sumTwoDistinctPow3Seq`: for every `n >= 1`, `a(n) mod 3 = 1` iff `n = 1` or
`n = A038464(k) / 2 + 1` for some `k >= 1`. -/
theorem oeisA385912_mod_three_sumTwoDistinctPow3Seq :
    StrictMonoOn sumTwoDistinctPow3Seq {k : ℕ | 1 ≤ k} ∧
      sumTwoDistinctPow3Seq '' {k : ℕ | 1 ≤ k} = {s : ℕ | IsSumTwoDistinctPow3 s} ∧
      ∀ n : ℕ, 1 ≤ n →
        (oeisA385912 n % 3 = 1 ↔
          n = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = sumTwoDistinctPow3Seq k / 2 + 1) := by
  have hmono0 : StrictMono (Nat.nth IsSumTwoDistinctPow3) :=
    Nat.nth_strictMono infinite_isSumTwoDistinctPow3
  have hrange0 : Set.range (Nat.nth IsSumTwoDistinctPow3) = {s : ℕ | IsSumTwoDistinctPow3 s} :=
    Nat.range_nth_of_infinite infinite_isSumTwoDistinctPow3
  have hmono : StrictMonoOn sumTwoDistinctPow3Seq {k : ℕ | 1 ≤ k} := by
    intro a ha b hb hab
    change 1 ≤ a at ha
    change 1 ≤ b at hb
    exact hmono0 (show a - 1 < b - 1 by omega)
  have himg : sumTwoDistinctPow3Seq '' {k : ℕ | 1 ≤ k} = {s : ℕ | IsSumTwoDistinctPow3 s} := by
    rw [← hrange0]
    ext s
    simp only [Set.mem_image, Set.mem_ofPred, Set.mem_range, sumTwoDistinctPow3Seq]
    constructor
    · rintro ⟨k, _, rfl⟩; exact ⟨k - 1, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j + 1, by omega, by simp⟩
  have heven : ∀ s : ℕ, IsSumTwoDistinctPow3 s → 2 ∣ s := by
    rintro s ⟨i, j, _, rfl⟩
    have hodd : ∀ t : ℕ, 3 ^ t % 2 = 1 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ]; omega
    have hi := hodd i
    have hj := hodd j
    omega
  refine ⟨hmono, himg, fun n hn => ?_⟩
  rw [(oeisA385912_mod_three_classification hn).2]
  constructor
  · rintro (rfl | ⟨i, j, hij, h⟩)
    · exact Or.inl rfl
    · right
      have hmem : 2 * (n - 1) ∈ sumTwoDistinctPow3Seq '' {k : ℕ | 1 ≤ k} := by
        rw [himg]; exact ⟨i, j, hij, h⟩
      rcases hmem with ⟨k, hk, hkeq⟩
      exact ⟨k, hk, by rw [hkeq]; omega⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inl rfl
    · right
      have hmem : sumTwoDistinctPow3Seq k ∈ {s : ℕ | IsSumTwoDistinctPow3 s} := by
        rw [← himg]; exact ⟨k, hk, rfl⟩
      have hdvd := heven _ hmem
      rcases hmem with ⟨i, j, hij, h⟩
      refine ⟨i, j, hij, ?_⟩
      rcases hdvd with ⟨q, hq⟩
      rw [hq] at h ⊢
      omega

/-- Verbatim satisfaction of Paul D. Hanna's second and third mod-`3` conjectures by the signed
first subdiagonal `T(n + 2, n) = -a(n)` of OEIS A385910: for every `n >= 1`,
`T(n + 2, n) = 1 (mod 3)` iff `n = 3^k + 1` (`k >= 0`), and `T(n + 2, n) = 2 (mod 3)` iff `n = 1`
or `n = A038464(k) / 2 + 1` (`k >= 1`). -/
theorem oeisA385910_signed_subdiag_mod_three {n : ℕ} (hn : 1 ≤ n) :
    (oeisA385910 (n + 2) n ≡ 1 [ZMOD 3] ↔ ∃ k : ℕ, n = 3 ^ k + 1) ∧
      (oeisA385910 (n + 2) n ≡ 2 [ZMOD 3] ↔
        n = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = sumTwoDistinctPow3Seq k / 2 + 1) := by
  have hneg : oeisA385910 (n + 2) n = -(oeisA385912 n : ℤ) := by
    have h := oeisA385912_eq_neg_subdiag n hn
    linarith
  rw [hneg, ← (oeisA385912_mod_three_classification hn).1,
    ← oeisA385912_mod_three_sumTwoDistinctPow3Seq.2.2 n hn]
  set a := oeisA385912 n
  refine ⟨?_, ?_⟩ <;> (rw [Int.modEq_iff_dvd]; constructor)
  · rintro ⟨q, hq⟩; omega
  · intro hm
    refine ⟨((a / 3 : ℕ) : ℤ) + 1, ?_⟩
    have h0 : a = 3 * (a / 3) + 2 := by have h := (Nat.div_add_mod a 3).symm; rwa [hm] at h
    have hdiv : (a : ℤ) = 3 * ((a / 3 : ℕ) : ℤ) + 2 := by exact_mod_cast h0
    linarith
  · rintro ⟨q, hq⟩; omega
  · intro hm
    refine ⟨((a / 3 : ℕ) : ℤ) + 1, ?_⟩
    have h0 : a = 3 * (a / 3) + 1 := by have h := (Nat.div_add_mod a 3).symm; rwa [hm] at h
    have hdiv : (a : ℤ) = 3 * ((a / 3 : ℕ) : ℤ) + 1 := by exact_mod_cast h0
    linarith

/-- Explicit refutation of the literal unsigned mod-`3` statements on OEIS A385912 (caused by
negating the signed subdiagonal `T(n + 2, n)`): at `n = 2 = 3^0 + 1`, `a(2) = 8 = 2 != 1 (mod 3)`,
and at `n = 1`, `a(1) = 1 != 2 (mod 3)`. -/
theorem not_oeisA385912_literal_unsigned_mod_three :
    (¬ ∀ n : ℕ, 1 ≤ n → (oeisA385912 n % 3 = 1 ↔ ∃ k : ℕ, n = 3 ^ k + 1)) ∧
      (¬ ∀ n : ℕ, 1 ≤ n →
        (oeisA385912 n % 3 = 2 ↔
          n = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = sumTwoDistinctPow3Seq k / 2 + 1)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := (h 2 (by omega)).mpr ⟨0, by norm_num⟩
    rw [oeisA385912_initial_values.2.1] at h2
    omega
  · have h1 := (h 1 (by omega)).mpr (Or.inl rfl)
    rw [oeisA385912_initial_values.1] at h1
    omega

private def threeFreeFact (n : ℕ) : ℕ :=
  n.factorial / 3 ^ padicValNat 3 n.factorial

private theorem fact_eq_pow3_mul_threeFreeFact (n : ℕ) :
    n.factorial = 3 ^ padicValNat 3 n.factorial * threeFreeFact n := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm

private theorem threeFreeFact_not_dvd (n : ℕ) : ¬ 3 ∣ threeFreeFact n := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rintro ⟨q, hq⟩
  have hf := fact_eq_pow3_mul_threeFreeFact n
  rw [hq, ← mul_assoc, ← pow_succ] at hf
  have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp ⟨q, hf⟩
  omega

private theorem cancel_coprime_nine {a b : ℤ} {u : ℕ} (hu : ¬ 3 ∣ u)
    (h : a * (u : ℤ) ≡ b * (u : ℤ) [ZMOD 9]) : a ≡ b [ZMOD 9] := by
  have hpow6 : (u : ℤ) ^ 6 ≡ 1 [ZMOD 9] := by
    set r := u % 9
    have hur : (u : ℤ) ≡ (r : ℤ) [ZMOD 9] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((u / 9 : ℕ) : ℤ), ?_⟩
      omega
    have hr6 : (r : ℤ) ^ 6 ≡ 1 [ZMOD 9] := by
      have hcases : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 := by omega
      rcases hcases with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;>
        (rw [Int.modEq_iff_dvd]; norm_num)
    exact (hur.pow 6).trans hr6
  calc a = a * 1 := (mul_one a).symm
    _ ≡ a * (u : ℤ) ^ 6 [ZMOD 9] := hpow6.symm.mul_left a
    _ = (a * (u : ℤ)) * (u : ℤ) ^ 5 := by ring
    _ ≡ (b * (u : ℤ)) * (u : ℤ) ^ 5 [ZMOD 9] := h.mul_right _
    _ = b * (u : ℤ) ^ 6 := by ring
    _ ≡ b * 1 [ZMOD 9] := hpow6.mul_left b
    _ = b := mul_one b

private theorem threeFreeFact_succ_of_not_dvd {n : ℕ} (hn : ¬ 3 ∣ n + 1) :
    threeFreeFact (n + 1) = (n + 1) * threeFreeFact n := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 := fact_eq_pow3_mul_threeFreeFact (n + 1)
  have h2 := fact_eq_pow3_mul_threeFreeFact n
  have hv : padicValNat 3 (n + 1).factorial = padicValNat 3 n.factorial := by
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero n),
      padicValNat.eq_zero_of_not_dvd hn, zero_add]
  conv_rhs at h1 => rw [hv]
  conv_lhs at h1 => rw [Nat.factorial_succ, h2]
  have h1' : 3 ^ padicValNat 3 n.factorial * threeFreeFact (n + 1) =
      3 ^ padicValNat 3 n.factorial * ((n + 1) * threeFreeFact n) := by rw [← h1]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) h1'

private theorem threeFreeFact_three_mul (N : ℕ) :
    (threeFreeFact (3 * N) : ℤ) ≡ (2 : ℤ) ^ N * (threeFreeFact N : ℤ) [ZMOD 9] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction N with
  | zero => simp [threeFreeFact]
  | succ N ih =>
    have hrel : threeFreeFact (3 * (N + 1)) * threeFreeFact N =
        (3 * N + 2) * (3 * N + 1) * threeFreeFact (3 * N) * threeFreeFact (N + 1) := by
      have hf3 := fact_eq_pow3_mul_threeFreeFact (3 * (N + 1))
      have hf30 := fact_eq_pow3_mul_threeFreeFact (3 * N)
      have hf1 := fact_eq_pow3_mul_threeFreeFact (N + 1)
      have hf0 := fact_eq_pow3_mul_threeFreeFact N
      have hN1 : (N + 1) * threeFreeFact N =
          3 ^ padicValNat 3 (N + 1) * threeFreeFact (N + 1) := by
        have hv : padicValNat 3 (N + 1).factorial =
            padicValNat 3 (N + 1) + padicValNat 3 N.factorial := by
          rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero N)]
        conv_rhs at hf1 => rw [hv, pow_add]
        conv_lhs at hf1 => rw [Nat.factorial_succ, hf0]
        have h' : 3 ^ padicValNat 3 N.factorial * ((N + 1) * threeFreeFact N) =
            3 ^ padicValNat 3 N.factorial *
              (3 ^ padicValNat 3 (N + 1) * threeFreeFact (N + 1)) :=
          (by ring : _ = (N + 1) * (3 ^ padicValNat 3 N.factorial * threeFreeFact N)).trans
            (hf1.trans (by ring))
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) h'
      have hstep3 : (3 * (N + 1)).factorial =
          3 * (N + 1) * (3 * N + 2) * (3 * N + 1) * (3 * N).factorial := by
        rw [show 3 * (N + 1) = (3 * N + 2) + 1 by omega, Nat.factorial_succ,
          show 3 * N + 2 = (3 * N + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hv3 : padicValNat 3 (3 * (N + 1)).factorial =
          1 + padicValNat 3 (N + 1) + padicValNat 3 (3 * N).factorial := by
        have hne1 : 3 * (N + 1) ≠ 0 := by omega
        have hne2 : 3 * (N + 1) * (3 * N + 2) ≠ 0 := Nat.mul_ne_zero hne1 (by omega)
        have hne3 : 3 * (N + 1) * (3 * N + 2) * (3 * N + 1) ≠ 0 :=
          Nat.mul_ne_zero hne2 (by omega)
        rw [hstep3, padicValNat.mul hne3 (Nat.factorial_ne_zero _),
          padicValNat.mul hne2 (by omega), padicValNat.mul hne1 (by omega),
          padicValNat.mul (by omega) (by omega), padicValNat.self (by omega),
          padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 3 * N + 2 by omega),
          padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 3 * N + 1 by omega), add_zero, add_zero]
      have hmul : 3 ^ padicValNat 3 (3 * (N + 1)).factorial *
          (threeFreeFact (3 * (N + 1)) * threeFreeFact N) =
          3 ^ padicValNat 3 (3 * (N + 1)).factorial *
          ((3 * N + 2) * (3 * N + 1) * threeFreeFact (3 * N) * threeFreeFact (N + 1)) := by
        calc 3 ^ padicValNat 3 (3 * (N + 1)).factorial *
                (threeFreeFact (3 * (N + 1)) * threeFreeFact N)
            = (3 * (N + 1)).factorial * threeFreeFact N := by
                conv_rhs => rw [hf3]
                ring
          _ = 3 * ((N + 1) * threeFreeFact N) * (3 * N + 2) * (3 * N + 1) *
                (3 ^ padicValNat 3 (3 * N).factorial * threeFreeFact (3 * N)) := by
                conv_lhs => rw [hstep3, hf30]
                ring
          _ = (3 ^ 1 * 3 ^ padicValNat 3 (N + 1) * 3 ^ padicValNat 3 (3 * N).factorial) *
                ((3 * N + 2) * (3 * N + 1) * threeFreeFact (3 * N) * threeFreeFact (N + 1)) := by
                rw [hN1]; ring
          _ = _ := by rw [hv3, pow_add, pow_add, pow_one]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul
    refine cancel_coprime_nine (threeFreeFact_not_dvd N) ?_
    have hrelz : (threeFreeFact (3 * (N + 1)) : ℤ) * (threeFreeFact N : ℤ) =
        ((3 * N + 2 : ℤ) * (3 * N + 1)) * (threeFreeFact (3 * N) : ℤ) *
          (threeFreeFact (N + 1) : ℤ) := by exact_mod_cast hrel
    have hpair : (3 * N + 2 : ℤ) * (3 * N + 1) ≡ 2 [ZMOD 9] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-((N : ℤ) ^ 2 + (N : ℤ)), by ring⟩
    rw [hrelz, pow_succ']
    calc ((3 * N + 2 : ℤ) * (3 * N + 1)) * (threeFreeFact (3 * N) : ℤ) *
            (threeFreeFact (N + 1) : ℤ)
        ≡ 2 * ((2 : ℤ) ^ N * (threeFreeFact N : ℤ)) * (threeFreeFact (N + 1) : ℤ) [ZMOD 9] :=
            (hpair.mul ih).mul_right _
      _ = 2 * (2 : ℤ) ^ N * (threeFreeFact (N + 1) : ℤ) * (threeFreeFact N : ℤ) := by ring

private theorem threeFreeFact_three_mul_sub_one (N : ℕ) (hN : 1 ≤ N) :
    (threeFreeFact (3 * N - 1) : ℤ) ≡ (2 : ℤ) ^ N * (threeFreeFact (N - 1) : ℤ) [ZMOD 9] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hstep : ∀ k : ℕ, 1 ≤ k →
      k * threeFreeFact (k - 1) = 3 ^ padicValNat 3 k * threeFreeFact k := by
    intro k hk
    have h1 := fact_eq_pow3_mul_threeFreeFact k
    have h2 := fact_eq_pow3_mul_threeFreeFact (k - 1)
    have hfk : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
      rw [show k - 1 + 1 = k by omega]
    have hv : padicValNat 3 k.factorial =
        padicValNat 3 k + padicValNat 3 (k - 1).factorial := by
      rw [hfk, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    conv_rhs at h1 => rw [hv, pow_add]
    conv_lhs at h1 => rw [hfk, h2]
    have h' : 3 ^ padicValNat 3 (k - 1).factorial * (k * threeFreeFact (k - 1)) =
        3 ^ padicValNat 3 (k - 1).factorial * (3 ^ padicValNat 3 k * threeFreeFact k) :=
      (by ring : _ = k * (3 ^ padicValNat 3 (k - 1).factorial * threeFreeFact (k - 1))).trans
        (h1.trans (by ring))
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) h'
  set u := N / 3 ^ padicValNat 3 N
  have hNu : N = 3 ^ padicValNat 3 N * u := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hu3 : ¬ 3 ∣ u := by
    rintro ⟨q, hq⟩
    rw [hq, ← mul_assoc, ← pow_succ] at hNu
    have hle := (padicValNat_dvd_iff_le (show N ≠ 0 by omega)).mp ⟨q, hNu⟩
    omega
  have h1 : u * threeFreeFact (N - 1) = threeFreeFact N := by
    have hs := hstep N hN
    have hs' : 3 ^ padicValNat 3 N * (u * threeFreeFact (N - 1)) =
        3 ^ padicValNat 3 N * threeFreeFact N := by
      rw [← mul_assoc, ← hNu, hs]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < 3 by omega)) hs'
  have h3 : u * threeFreeFact (3 * N - 1) = threeFreeFact (3 * N) := by
    have hs := hstep (3 * N) (by omega)
    have hv3 : padicValNat 3 (3 * N) = 1 + padicValNat 3 N := by
      rw [padicValNat.mul (by omega) (by omega), padicValNat.self (by omega)]
    rw [hv3, pow_add, pow_one] at hs
    have hs' : (3 * 3 ^ padicValNat 3 N) * (u * threeFreeFact (3 * N - 1)) =
        (3 * 3 ^ padicValNat 3 N) * threeFreeFact (3 * N) := by
      rw [show (3 * 3 ^ padicValNat 3 N) * (u * threeFreeFact (3 * N - 1)) =
        3 * (3 ^ padicValNat 3 N * u) * threeFreeFact (3 * N - 1) by ring, ← hNu, hs, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hs'
  refine cancel_coprime_nine hu3 ?_
  calc (threeFreeFact (3 * N - 1) : ℤ) * (u : ℤ)
      = (threeFreeFact (3 * N) : ℤ) := by
          have h3' : threeFreeFact (3 * N - 1) * u = threeFreeFact (3 * N) := by rw [mul_comm, h3]
          exact_mod_cast h3'
    _ ≡ (2 : ℤ) ^ N * (threeFreeFact N : ℤ) [ZMOD 9] := threeFreeFact_three_mul N
    _ = (2 : ℤ) ^ N * (threeFreeFact (N - 1) : ℤ) * (u : ℤ) := by
          have h1z : (threeFreeFact N : ℤ) = (u : ℤ) * (threeFreeFact (N - 1) : ℤ) := by
            exact_mod_cast h1.symm
          rw [h1z]; ring

private theorem choose_threeFreeFact_rel {a b : ℕ} (hab : b ≤ a)
    (hnd : ¬ 3 ∣ Nat.choose a b) :
    (Nat.choose a b : ℤ) * (threeFreeFact b : ℤ) * (threeFreeFact (a - b) : ℤ) =
      (threeFreeFact a : ℤ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hch := Nat.choose_mul_factorial_mul_factorial hab
  have hv0 : padicValNat 3 (Nat.choose a b) = 0 := padicValNat.eq_zero_of_not_dvd hnd
  have hva : padicValNat 3 a.factorial =
      padicValNat 3 b.factorial + padicValNat 3 (a - b).factorial := by
    have hv := congr_arg (padicValNat 3) hch.symm
    have hcne : Nat.choose a b ≠ 0 := ne_of_gt (Nat.choose_pos hab)
    rw [padicValNat.mul (Nat.mul_ne_zero hcne (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _),
      padicValNat.mul hcne (Nat.factorial_ne_zero _),
      hv0, zero_add] at hv
    exact hv
  conv_rhs at hch => rw [fact_eq_pow3_mul_threeFreeFact a, hva]
  conv_lhs at hch =>
    rw [fact_eq_pow3_mul_threeFreeFact b, fact_eq_pow3_mul_threeFreeFact (a - b)]
  have hmul : 3 ^ (padicValNat 3 b.factorial + padicValNat 3 (a - b).factorial) *
      (Nat.choose a b * threeFreeFact b * threeFreeFact (a - b)) =
      3 ^ (padicValNat 3 b.factorial + padicValNat 3 (a - b).factorial) *
      threeFreeFact a := by rw [← hch, pow_add]; ring
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul

private theorem choose_nine_q_sub_one_mod_nine {q : ℕ} (hq : 1 ≤ q)
    (hnd : ¬ 3 ∣ Nat.choose (3 * q - 1) (q - 1)) :
    (Nat.choose (9 * q - 1) (3 * q - 1) : ℤ) ≡
      (Nat.choose (3 * q - 1) (q - 1) : ℤ) [ZMOD 9] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnd3 : ¬ 3 ∣ Nat.choose (9 * q - 1) (3 * q - 1) := by
    have h1 := choose_three_m_sub_one_mod_three (3 * q) (by omega)
    have h2 := choose_three_m_sub_one_mod_three q hq
    rw [show 3 * (3 * q) - 1 = 9 * q - 1 by omega] at h1
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 9 * q - 1) (k := 3 * q - 1) (p := 3)
    change Nat.choose (9 * q - 1) (3 * q - 1) % 3 = _ at hluc
    rw [show (9 * q - 1) % 3 = 2 by omega, show (3 * q - 1) % 3 = 2 by omega,
      show (9 * q - 1) / 3 = 3 * q - 1 by omega, show (3 * q - 1) / 3 = q - 1 by omega,
      Nat.choose_self, one_mul] at hluc
    omega
  have hr1 := choose_threeFreeFact_rel (show q - 1 ≤ 3 * q - 1 by omega) hnd
  have hr3 := choose_threeFreeFact_rel (show 3 * q - 1 ≤ 9 * q - 1 by omega) hnd3
  rw [show 3 * q - 1 - (q - 1) = 2 * q by omega] at hr1
  rw [show 9 * q - 1 - (3 * q - 1) = 6 * q by omega] at hr3
  have ha : (threeFreeFact (9 * q - 1) : ℤ) ≡
      (2 : ℤ) ^ (3 * q) * (threeFreeFact (3 * q - 1) : ℤ) [ZMOD 9] := by
    simpa [show 3 * (3 * q) - 1 = 9 * q - 1 by omega] using
      threeFreeFact_three_mul_sub_one (3 * q) (by omega)
  have hb := threeFreeFact_three_mul_sub_one q hq
  have hc : (threeFreeFact (6 * q) : ℤ) ≡
      (2 : ℤ) ^ (2 * q) * (threeFreeFact (2 * q) : ℤ) [ZMOD 9] := by
    simpa [show 3 * (2 * q) = 6 * q by omega] using threeFreeFact_three_mul (2 * q)
  have h2pow : (2 : ℤ) ^ q * (2 : ℤ) ^ (2 * q) = (2 : ℤ) ^ (3 * q) := by
    rw [← pow_add]; congr 1; omega
  have h2nd : ¬ 3 ∣ 2 ^ (3 * q) := by
    have hmod : ∀ n : ℕ, 2 ^ n % 3 ≠ 0 := by
      intro n; induction n with | zero => omega | succ n ih => rw [pow_succ]; omega
    have := hmod (3 * q); omega
  refine cancel_coprime_nine (threeFreeFact_not_dvd (q - 1))
    (cancel_coprime_nine (threeFreeFact_not_dvd (2 * q))
      (cancel_coprime_nine h2nd ?_))
  have hlhs : (threeFreeFact (9 * q - 1) : ℤ) ≡
      (Nat.choose (9 * q - 1) (3 * q - 1) : ℤ) * (threeFreeFact (q - 1) : ℤ) *
        (threeFreeFact (2 * q) : ℤ) * ((2 ^ (3 * q) : ℕ) : ℤ) [ZMOD 9] := by
    rw [← hr3]
    calc (Nat.choose (9 * q - 1) (3 * q - 1) : ℤ) * (threeFreeFact (3 * q - 1) : ℤ) *
            (threeFreeFact (6 * q) : ℤ)
        ≡ (Nat.choose (9 * q - 1) (3 * q - 1) : ℤ) *
            ((2 : ℤ) ^ q * (threeFreeFact (q - 1) : ℤ)) *
            ((2 : ℤ) ^ (2 * q) * (threeFreeFact (2 * q) : ℤ)) [ZMOD 9] :=
            (hb.mul_left _).mul hc
      _ = _ := by push_cast; rw [← h2pow]; ring
  calc (Nat.choose (9 * q - 1) (3 * q - 1) : ℤ) * (threeFreeFact (q - 1) : ℤ) *
          (threeFreeFact (2 * q) : ℤ) * ((2 ^ (3 * q) : ℕ) : ℤ)
      ≡ (threeFreeFact (9 * q - 1) : ℤ) [ZMOD 9] := hlhs.symm
    _ ≡ (2 : ℤ) ^ (3 * q) * (threeFreeFact (3 * q - 1) : ℤ) [ZMOD 9] := ha
    _ = (Nat.choose (3 * q - 1) (q - 1) : ℤ) * (threeFreeFact (q - 1) : ℤ) *
          (threeFreeFact (2 * q) : ℤ) * ((2 ^ (3 * q) : ℕ) : ℤ) := by
          rw [← hr1]; push_cast; ring

private theorem choose_repunit3_mod_nine (s : ℕ) (hs : 1 ≤ s) :
    let u := (3 ^ s - 1) / 2
    (Nat.choose (3 * u + 1) u : ℤ) ≡ 4 [ZMOD 9] := by
  have h2pow_nd : ∀ n : ℕ, ¬ 3 ∣ 2 ^ n := by
    intro n
    have hmod : 2 ^ n % 3 ≠ 0 := by
      induction n with | zero => omega | succ n ih => rw [pow_succ]; omega
    omega
  induction s with
  | zero => omega
  | succ s ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · norm_num [Nat.choose]
    · have hs1 : 1 ≤ s := by omega
      set v := (3 ^ s - 1) / 2
      have h2v : 2 * v + 1 = 3 ^ s := by
        have hodd : ∀ t : ℕ, 3 ^ t % 2 = 1 := fun t => by
          induction t with | zero => rfl | succ r ihr => rw [pow_succ, Nat.mul_mod, ihr]
        have hdm := Nat.div_add_mod (3 ^ s) 2
        have hpos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by omega)
        rw [hodd s] at hdm
        dsimp only [v]
        omega
      have hu_eq : (3 ^ (s + 1) - 1) / 2 = 3 * v + 1 := by
        rw [pow_succ']; omega
      change (Nat.choose (3 * ((3 ^ (s + 1) - 1) / 2) + 1) ((3 ^ (s + 1) - 1) / 2) : ℤ) ≡
        4 [ZMOD 9]
      rw [hu_eq, show 3 * (3 * v + 1) + 1 = 9 * v + 4 by omega]
      have hnd_v : ¬ 3 ∣ Nat.choose (3 * v + 1) v := by
        have h := choose_three_q_add_one_mod_three v
        rw [if_pos ⟨s, h2v⟩] at h; omega
      have hnd_u : ¬ 3 ∣ Nat.choose (9 * v + 4) (3 * v + 1) := by
        have h := choose_three_q_add_one_mod_three (3 * v + 1)
        rw [show 3 * (3 * v + 1) + 1 = 9 * v + 4 by omega,
          if_pos ⟨s + 1, by rw [pow_succ']; omega⟩] at h
        omega
      have hrv := choose_threeFreeFact_rel (show v ≤ 3 * v + 1 by omega) hnd_v
      have hru := choose_threeFreeFact_rel (show 3 * v + 1 ≤ 9 * v + 4 by omega) hnd_u
      rw [show 3 * v + 1 - v = 2 * v + 1 by omega] at hrv
      rw [show 9 * v + 4 - (3 * v + 1) = 6 * v + 3 by omega] at hru
      have ha : (threeFreeFact (9 * v + 4) : ℤ) ≡
          4 * (2 : ℤ) ^ (3 * v + 1) * (threeFreeFact (3 * v + 1) : ℤ) [ZMOD 9] := by
        rw [show 9 * v + 4 = (3 * (3 * v + 1)) + 1 by omega,
          threeFreeFact_succ_of_not_dvd (by omega)]
        push_cast
        have h94 : (3 * (3 * (v : ℤ) + 1) + 1) ≡ 4 [ZMOD 9] := by
          rw [Int.modEq_iff_dvd]; refine ⟨-(v : ℤ), by ring⟩
        simpa [mul_assoc] using h94.mul (threeFreeFact_three_mul (3 * v + 1))
      have hb : (threeFreeFact (3 * v + 1) : ℤ) ≡
          4 * (2 : ℤ) ^ v * (threeFreeFact v : ℤ) [ZMOD 9] := by
        rw [threeFreeFact_succ_of_not_dvd (by omega)]
        push_cast
        have hv1 : v % 3 = 1 := by
          have : 3 ∣ 3 ^ s := ⟨3 ^ (s - 1), by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']⟩
          omega
        have h31 : (3 * (v : ℤ) + 1) ≡ 4 [ZMOD 9] := by
          rw [Int.modEq_iff_dvd]; refine ⟨-((v / 3 : ℕ) : ℤ), by omega⟩
        simpa [mul_assoc] using h31.mul (threeFreeFact_three_mul v)
      have hc : (threeFreeFact (6 * v + 3) : ℤ) ≡
          (2 : ℤ) ^ (2 * v + 1) * (threeFreeFact (2 * v + 1) : ℤ) [ZMOD 9] := by
        simpa [show 3 * (2 * v + 1) = 6 * v + 3 by omega] using
          threeFreeFact_three_mul (2 * v + 1)
      have hstep : (Nat.choose (9 * v + 4) (3 * v + 1) : ℤ) ≡
          (Nat.choose (3 * v + 1) v : ℤ) [ZMOD 9] := by
        refine cancel_coprime_nine (threeFreeFact_not_dvd v)
          (cancel_coprime_nine (threeFreeFact_not_dvd (2 * v + 1))
            (cancel_coprime_nine (h2pow_nd (3 * v + 1))
              (cancel_coprime_nine (show ¬ 3 ∣ 4 by omega) ?_)))
        have h2eq : (2 : ℤ) ^ v * (2 : ℤ) ^ (2 * v + 1) = (2 : ℤ) ^ (3 * v + 1) := by
          rw [← pow_add]; congr 1; omega
        have hlhs : (threeFreeFact (9 * v + 4) : ℤ) ≡
            (Nat.choose (9 * v + 4) (3 * v + 1) : ℤ) * (threeFreeFact v : ℤ) *
              (threeFreeFact (2 * v + 1) : ℤ) * ((2 ^ (3 * v + 1) : ℕ) : ℤ) * ((4 : ℕ) : ℤ)
              [ZMOD 9] := by
          rw [← hru]
          calc (Nat.choose (9 * v + 4) (3 * v + 1) : ℤ) * (threeFreeFact (3 * v + 1) : ℤ) *
                  (threeFreeFact (6 * v + 3) : ℤ)
              ≡ (Nat.choose (9 * v + 4) (3 * v + 1) : ℤ) *
                  (4 * (2 : ℤ) ^ v * (threeFreeFact v : ℤ)) *
                  ((2 : ℤ) ^ (2 * v + 1) * (threeFreeFact (2 * v + 1) : ℤ)) [ZMOD 9] :=
                  (hb.mul_left _).mul hc
            _ = _ := by push_cast; rw [← h2eq]; ring
        calc (Nat.choose (9 * v + 4) (3 * v + 1) : ℤ) * (threeFreeFact v : ℤ) *
                (threeFreeFact (2 * v + 1) : ℤ) * ((2 ^ (3 * v + 1) : ℕ) : ℤ) * ((4 : ℕ) : ℤ)
            ≡ (threeFreeFact (9 * v + 4) : ℤ) [ZMOD 9] := hlhs.symm
          _ ≡ 4 * (2 : ℤ) ^ (3 * v + 1) * (threeFreeFact (3 * v + 1) : ℤ) [ZMOD 9] := ha
          _ = (Nat.choose (3 * v + 1) v : ℤ) * (threeFreeFact v : ℤ) *
                (threeFreeFact (2 * v + 1) : ℤ) * ((2 ^ (3 * v + 1) : ℕ) : ℤ) * ((4 : ℕ) : ℤ) := by
                rw [← hrv]; push_cast; ring
      exact hstep.trans (ih hs1)

private theorem choose_nonadj_pow3_mod_nine (s : ℕ) (hs : 1 ≤ s) :
    let u := (3 ^ s - 1) / 2
    let m := 3 * u + 2
    (Nat.choose (3 * m - 1) (m - 1) : ℤ) ≡ 2 [ZMOD 9] := by
  intro u m
  have h2pow_nd : ∀ n : ℕ, ¬ 3 ∣ 2 ^ n := by
    intro n
    have hmod : 2 ^ n % 3 ≠ 0 := by
      induction n with | zero => omega | succ n ih => rw [pow_succ]; omega
    omega
  have h2u : 2 * u + 1 = 3 ^ s := by
    have hodd : ∀ t : ℕ, 3 ^ t % 2 = 1 := fun t => by
      induction t with | zero => rfl | succ r ihr => rw [pow_succ, Nat.mul_mod, ihr]
    have hdm := Nat.div_add_mod (3 ^ s) 2
    have hpos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by omega)
    rw [hodd s] at hdm
    dsimp only [u]
    omega
  have hnd_u : ¬ 3 ∣ Nat.choose (3 * u + 1) u := by
    have h := choose_three_q_add_one_mod_three u
    rw [if_pos ⟨s, h2u⟩] at h; omega
  have hnd_m : ¬ 3 ∣ Nat.choose (3 * m - 1) (m - 1) := by
    have h := choose_three_m_sub_one_mod_three m (by omega)
    have hnot1 : ¬ ∃ k : ℕ, m = 3 ^ k := by
      rintro ⟨k, hk⟩
      rcases k with _ | k'
      · omega
      · rw [pow_succ'] at hk; omega
    have hex2 : ∃ i j : ℕ, i < j ∧ 2 * m = 3 ^ i + 3 ^ j :=
      ⟨0, s + 1, by omega, by rw [pow_zero, pow_succ']; omega⟩
    rw [if_neg hnot1, if_pos hex2] at h; omega
  have hru := choose_threeFreeFact_rel (show u ≤ 3 * u + 1 by omega) hnd_u
  have hrm := choose_threeFreeFact_rel (show m - 1 ≤ 3 * m - 1 by omega) hnd_m
  rw [show 3 * u + 1 - u = 2 * u + 1 by omega] at hru
  rw [show 3 * m - 1 - (m - 1) = 6 * u + 4 by omega,
    show 3 * m - 1 = 9 * u + 5 by omega, show m - 1 = 3 * u + 1 by omega] at hrm
  have ha : (threeFreeFact (9 * u + 5) : ℤ) ≡
      2 * (2 : ℤ) ^ (3 * u + 1) * (threeFreeFact (3 * u + 1) : ℤ) [ZMOD 9] := by
    rw [show 9 * u + 5 = (9 * u + 4) + 1 by omega, threeFreeFact_succ_of_not_dvd (by omega),
      show 9 * u + 4 = (3 * (3 * u + 1)) + 1 by omega, threeFreeFact_succ_of_not_dvd (by omega)]
    push_cast
    have hprod : ((9 * (u : ℤ) + 4 + 1) * (3 * (3 * (u : ℤ) + 1) + 1)) ≡ 2 [ZMOD 9] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-(9 * (u : ℤ) ^ 2 + 9 * (u : ℤ) + 2), by ring⟩
    calc (3 * (3 * (u : ℤ) + 1) + 1 + 1) * ((3 * (3 * (u : ℤ) + 1) + 1) *
            (threeFreeFact (3 * (3 * u + 1)) : ℤ))
        = ((9 * (u : ℤ) + 4 + 1) * (3 * (3 * (u : ℤ) + 1) + 1)) *
            (threeFreeFact (3 * (3 * u + 1)) : ℤ) := by ring
      _ ≡ 2 * ((2 : ℤ) ^ (3 * u + 1) * (threeFreeFact (3 * u + 1) : ℤ)) [ZMOD 9] :=
            hprod.mul (threeFreeFact_three_mul (3 * u + 1))
      _ = 2 * (2 : ℤ) ^ (3 * u + 1) * (threeFreeFact (3 * u + 1) : ℤ) := by ring
  have hb : (threeFreeFact (3 * u + 1) : ℤ) ≡
      (3 * (u : ℤ) + 1) * (2 : ℤ) ^ u * (threeFreeFact u : ℤ) [ZMOD 9] := by
    rw [threeFreeFact_succ_of_not_dvd (by omega)]
    push_cast
    simpa [mul_assoc] using (threeFreeFact_three_mul u).mul_left (3 * (u : ℤ) + 1)
  have hc : (threeFreeFact (6 * u + 4) : ℤ) ≡
      (6 * (u : ℤ) + 4) * (2 : ℤ) ^ (2 * u + 1) * (threeFreeFact (2 * u + 1) : ℤ) [ZMOD 9] := by
    rw [show 6 * u + 4 = (3 * (2 * u + 1)) + 1 by omega,
      threeFreeFact_succ_of_not_dvd (by omega)]
    push_cast
    simpa [show (3 * (2 * (u : ℤ) + 1) + 1) = 6 * (u : ℤ) + 4 by ring, mul_assoc] using
      (threeFreeFact_three_mul (2 * u + 1)).mul_left (6 * (u : ℤ) + 4)
  have hprod36 : (3 * (u : ℤ) + 1) * (6 * (u : ℤ) + 4) ≡ 4 [ZMOD 9] := by
    rw [Int.modEq_iff_dvd]; refine ⟨-(2 * (u : ℤ) ^ 2 + 2 * (u : ℤ)), by ring⟩
  have hch_u : (Nat.choose (3 * u + 1) u : ℤ) ≡ 4 [ZMOD 9] := choose_repunit3_mod_nine s hs
  refine cancel_coprime_nine (threeFreeFact_not_dvd u)
    (cancel_coprime_nine (threeFreeFact_not_dvd (2 * u + 1))
      (cancel_coprime_nine (h2pow_nd (3 * u + 1))
        (cancel_coprime_nine (show ¬ 3 ∣ 4 by omega) ?_)))
  have h2eq : (2 : ℤ) ^ u * (2 : ℤ) ^ (2 * u + 1) = (2 : ℤ) ^ (3 * u + 1) := by
    rw [← pow_add]; congr 1; omega
  have hlhs : (threeFreeFact (9 * u + 5) : ℤ) ≡
      (Nat.choose (9 * u + 5) (3 * u + 1) : ℤ) * (threeFreeFact u : ℤ) *
        (threeFreeFact (2 * u + 1) : ℤ) * ((2 ^ (3 * u + 1) : ℕ) : ℤ) * ((4 : ℕ) : ℤ) [ZMOD 9] := by
    rw [← hrm]
    calc (Nat.choose (9 * u + 5) (3 * u + 1) : ℤ) * (threeFreeFact (3 * u + 1) : ℤ) *
            (threeFreeFact (6 * u + 4) : ℤ)
        ≡ (Nat.choose (9 * u + 5) (3 * u + 1) : ℤ) *
            ((3 * (u : ℤ) + 1) * (2 : ℤ) ^ u * (threeFreeFact u : ℤ)) *
            ((6 * (u : ℤ) + 4) * (2 : ℤ) ^ (2 * u + 1) * (threeFreeFact (2 * u + 1) : ℤ))
            [ZMOD 9] := (hb.mul_left _).mul hc
      _ = (Nat.choose (9 * u + 5) (3 * u + 1) : ℤ) * (threeFreeFact u : ℤ) *
            (threeFreeFact (2 * u + 1) : ℤ) * ((2 : ℤ) ^ u * (2 : ℤ) ^ (2 * u + 1)) *
            ((3 * (u : ℤ) + 1) * (6 * (u : ℤ) + 4)) := by ring
      _ ≡ (Nat.choose (9 * u + 5) (3 * u + 1) : ℤ) * (threeFreeFact u : ℤ) *
            (threeFreeFact (2 * u + 1) : ℤ) * ((2 ^ (3 * u + 1) : ℕ) : ℤ) * ((4 : ℕ) : ℤ)
            [ZMOD 9] := by
            rw [h2eq]; push_cast; exact hprod36.mul_left _
  calc (Nat.choose (3 * m - 1) (m - 1) : ℤ) * (threeFreeFact u : ℤ) *
          (threeFreeFact (2 * u + 1) : ℤ) * ((2 ^ (3 * u + 1) : ℕ) : ℤ) * ((4 : ℕ) : ℤ)
      = (Nat.choose (9 * u + 5) (3 * u + 1) : ℤ) * (threeFreeFact u : ℤ) *
          (threeFreeFact (2 * u + 1) : ℤ) * ((2 ^ (3 * u + 1) : ℕ) : ℤ) * ((4 : ℕ) : ℤ) := by
          rw [show 3 * m - 1 = 9 * u + 5 by omega, show m - 1 = 3 * u + 1 by omega]
    _ ≡ (threeFreeFact (9 * u + 5) : ℤ) [ZMOD 9] := hlhs.symm
    _ ≡ 2 * (2 : ℤ) ^ (3 * u + 1) * (threeFreeFact (3 * u + 1) : ℤ) [ZMOD 9] := ha
    _ = 2 * (Nat.choose (3 * u + 1) u : ℤ) *
          ((threeFreeFact u : ℤ) * (threeFreeFact (2 * u + 1) : ℤ) *
            ((2 ^ (3 * u + 1) : ℕ) : ℤ)) := by rw [← hru]; push_cast; ring
    _ ≡ (2 * 4) * ((threeFreeFact u : ℤ) * (threeFreeFact (2 * u + 1) : ℤ) *
          ((2 ^ (3 * u + 1) : ℕ) : ℤ)) [ZMOD 9] := (hch_u.mul_left 2).mul_right _
    _ = 2 * (threeFreeFact u : ℤ) * (threeFreeFact (2 * u + 1) : ℤ) *
          ((2 ^ (3 * u + 1) : ℕ) : ℤ) * ((4 : ℕ) : ℤ) := by push_cast; ring

/-- Exact four-stratum mod-`9` classification of all terms of OEIS A385912 prime to `3`, and
universal exclusion of `2 (mod 9)` and `5 (mod 9)`: for every `n >= 1`,
`a(n) mod 9 = 1` iff `n = 1`;
`a(n) mod 9 = 4` iff `n = 2 * 3^k + 1` (`k >= 0`, adjacent exponents `j = i + 1`);
`a(n) mod 9 = 7` iff `2 * (n - 1) = 3^i + 3^j` with `i + 2 <= j` (non-adjacent exponents);
`a(n) mod 9 = 8` iff `n = 3^k + 1` (`k >= 0`);
and `a(n) mod 9` is never `2` or `5`. -/
theorem oeisA385912_mod_nine_classification {n : ℕ} (hn : 1 ≤ n) :
    (oeisA385912 n % 9 = 1 ↔ n = 1) ∧
      (oeisA385912 n % 9 = 4 ↔ ∃ k : ℕ, n = 2 * 3 ^ k + 1) ∧
      (oeisA385912 n % 9 = 7 ↔ ∃ i j : ℕ, i + 2 ≤ j ∧ 2 * (n - 1) = 3 ^ i + 3 ^ j) ∧
      (oeisA385912 n % 9 = 8 ↔ ∃ k : ℕ, n = 3 ^ k + 1) ∧
      oeisA385912 n % 9 ≠ 2 ∧ oeisA385912 n % 9 ≠ 5 := by
  have hscale : ∀ k m : ℕ, 1 ≤ m → ¬ 3 ∣ Nat.choose (3 * m - 1) (m - 1) →
      (Nat.choose (3 * (3 ^ k * m) - 1) (3 ^ k * m - 1) : ℤ) ≡
        (Nat.choose (3 * m - 1) (m - 1) : ℤ) [ZMOD 9] := by
    intro k
    induction k with
    | zero => intro m _ _; simp
    | succ k ih =>
      intro m hm hnd
      have hnd_k : ¬ 3 ∣ Nat.choose (3 * (3 ^ k * m) - 1) (3 ^ k * m - 1) := by
        have hk_cong := Int.ModEq.of_dvd (show (3 : ℤ) ∣ 9 by norm_num) (ih m hm hnd)
        rw [Int.modEq_iff_dvd] at hk_cong
        rcases hk_cong with ⟨q, hq⟩
        intro hd
        rcases hd with ⟨r, hr⟩
        apply hnd
        have : (3 : ℤ) ∣ (Nat.choose (3 * m - 1) (m - 1) : ℤ) := by
          refine ⟨(r : ℤ) + q, ?_⟩
          have hrz : (Nat.choose (3 * (3 ^ k * m) - 1) (3 ^ k * m - 1) : ℤ) = 3 * (r : ℤ) := by
            exact_mod_cast hr
          linarith
        exact_mod_cast this
      rw [pow_succ', mul_assoc]
      have h9 := choose_nine_q_sub_one_mod_nine (q := 3 ^ k * m)
        (Nat.mul_pos (Nat.pow_pos (by omega)) hm) hnd_k
      rw [show 3 * (3 * (3 ^ k * m)) - 1 = 9 * (3 ^ k * m) - 1 by omega]
      exact h9.trans (ih m hm hnd)
  have hpow3 : ∀ k : ℕ, oeisA385912 (3 ^ k + 1) % 9 = 8 := by
    intro k
    have hm9 := oeisA385912_succ_mod_nine (3 ^ k) (Nat.pow_pos (by omega))
    have hc := hscale k 1 (by omega) (by norm_num)
    simp only [mul_one, show Nat.choose (3 * 1 - 1) (1 - 1) = 1 by norm_num, Nat.cast_one] at hc
    have htot := hm9.trans hc.neg
    rw [Int.modEq_iff_dvd] at htot
    rcases htot with ⟨q, hq⟩
    omega
  have hadj : ∀ k : ℕ, oeisA385912 (2 * 3 ^ k + 1) % 9 = 4 := by
    intro k
    have hm9 := oeisA385912_succ_mod_nine (3 ^ k * 2)
      (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
    have hc := hscale k 2 (by omega) (by norm_num [Nat.choose])
    rw [show Nat.choose (3 * 2 - 1) (2 - 1) = 5 by norm_num [Nat.choose]] at hc
    have htot := hm9.trans hc.neg
    rw [mul_comm] at htot
    rw [Int.modEq_iff_dvd] at htot
    rcases htot with ⟨q, hq⟩
    omega
  have hnonadj : ∀ i j : ℕ, i + 2 ≤ j → 2 * (n - 1) = 3 ^ i + 3 ^ j →
      oeisA385912 n % 9 = 7 := by
    intro i j hij heq
    set s := j - i - 1
    have hs1 : 1 ≤ s := by omega
    set u := (3 ^ s - 1) / 2
    have h2u : 2 * u + 1 = 3 ^ s := by
      have hodd : ∀ t : ℕ, 3 ^ t % 2 = 1 := fun t => by
        induction t with | zero => rfl | succ r ihr => rw [pow_succ, Nat.mul_mod, ihr]
      have hdm := Nat.div_add_mod (3 ^ s) 2
      have hpos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by omega)
      rw [hodd s] at hdm
      dsimp only [u]
      omega
    set m0 := 3 * u + 2
    have h2m0 : 2 * m0 = 1 + 3 ^ (s + 1) := by rw [pow_succ']; omega
    have hnm : n - 1 = 3 ^ i * m0 := by
      have hj_eq : j = i + (s + 1) := by omega
      rw [hj_eq, pow_add] at heq
      have h2 : 2 * (n - 1) = 2 * (3 ^ i * m0) := by
        calc 2 * (n - 1) = 3 ^ i * (1 + 3 ^ (s + 1)) := by rw [heq]; ring
          _ = 2 * (3 ^ i * m0) := by rw [← h2m0]; ring
      omega
    have hn_eq : n = 3 ^ i * m0 + 1 := by
      have hpos : 1 ≤ 3 ^ i * m0 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      omega
    have hch0 : (Nat.choose (3 * m0 - 1) (m0 - 1) : ℤ) ≡ 2 [ZMOD 9] :=
      choose_nonadj_pow3_mod_nine s hs1
    have hnd0 : ¬ 3 ∣ Nat.choose (3 * m0 - 1) (m0 - 1) := by
      have h3 := Int.ModEq.of_dvd (show (3 : ℤ) ∣ 9 by norm_num) hch0
      rw [Int.modEq_iff_dvd] at h3
      rcases h3 with ⟨q, hq⟩
      omega
    have hc := (hscale i m0 (by omega) hnd0).trans hch0
    have hm9 := (oeisA385912_succ_mod_nine (3 ^ i * m0)
      (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))).trans hc.neg
    rw [← hn_eq, Int.modEq_iff_dvd] at hm9
    rcases hm9 with ⟨q, hq⟩
    omega
  obtain ⟨hm3_2, hm3_1⟩ := oeisA385912_mod_three_classification hn
  have h1 : oeisA385912 n % 9 = 1 ↔ n = 1 := by
    constructor
    · intro hr
      have hmod1 : oeisA385912 n % 3 = 1 := by omega
      rcases hm3_1.mp hmod1 with rfl | ⟨i, j, hij, heq⟩
      · rfl
      · rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hij2
        · have hn_adj : n = 2 * 3 ^ i + 1 := by rw [pow_succ'] at heq; omega
          have := hadj i; rw [← hn_adj] at this; omega
        · have := hnonadj i j hij2 heq; omega
    · rintro rfl; simp [oeisA385912]
  have h4 : oeisA385912 n % 9 = 4 ↔ ∃ k : ℕ, n = 2 * 3 ^ k + 1 := by
    constructor
    · intro hr
      rcases hm3_1.mp (by omega) with rfl | ⟨i, j, hij, heq⟩
      · simp [oeisA385912] at hr
      · rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hij2
        · exact ⟨i, by rw [pow_succ'] at heq; omega⟩
        · have := hnonadj i j hij2 heq; omega
    · rintro ⟨k, rfl⟩; exact hadj k
  have h7 : oeisA385912 n % 9 = 7 ↔
      ∃ i j : ℕ, i + 2 ≤ j ∧ 2 * (n - 1) = 3 ^ i + 3 ^ j := by
    constructor
    · intro hr
      rcases hm3_1.mp (by omega) with rfl | ⟨i, j, hij, heq⟩
      · simp [oeisA385912] at hr
      · rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hij2
        · have hn_adj : n = 2 * 3 ^ i + 1 := by rw [pow_succ'] at heq; omega
          have := hadj i; rw [← hn_adj] at this; omega
        · exact ⟨i, j, hij2, heq⟩
    · rintro ⟨i, j, hij2, heq⟩; exact hnonadj i j hij2 heq
  have h8 : oeisA385912 n % 9 = 8 ↔ ∃ k : ℕ, n = 3 ^ k + 1 := by
    constructor
    · intro hr; exact hm3_2.mp (by omega)
    · rintro ⟨k, rfl⟩; exact hpow3 k
  have hne2 : oeisA385912 n % 9 ≠ 2 := by
    intro hr
    rcases hm3_2.mp (by omega) with ⟨k, rfl⟩
    have := hpow3 k; omega
  have hne5 : oeisA385912 n % 9 ≠ 5 := by
    intro hr
    rcases hm3_2.mp (by omega) with ⟨k, rfl⟩
    have := hpow3 k; omega
  exact ⟨h1, h4, h7, h8, hne2, hne5⟩

/-- Sharp universal mod-`72` supercongruence along the power-of-`3` stratum of OEIS A385912:
`a(3^k + 1) mod 72 = 8` for every `k >= 0`, and the modulus `72` is the exact greatest common
divisor of `{a(3^k + 1) - 8 : k >= 0}`, attained already by `gcd(a(4) - 8, a(10) - 8) = 72`. -/
theorem oeisA385912_pow_three_succ_mod_72 :
    (∀ k : ℕ, oeisA385912 (3 ^ k + 1) % 72 = 8) ∧
      Nat.gcd (oeisA385912 (3 ^ 1 + 1) - 8) (oeisA385912 (3 ^ 2 + 1) - 8) = 72 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun k => ?_, ?_⟩
  · have hm9 : oeisA385912 (3 ^ k + 1) % 9 = 8 :=
      (oeisA385912_mod_nine_classification (n := 3 ^ k + 1)
        (Nat.succ_le_succ (Nat.zero_le _))).2.2.2.1.mpr ⟨k, rfl⟩
    have h8dvd : 8 ∣ oeisA385912 (3 ^ k + 1) := by
      have h3k_all : ∀ t : ℕ, 3 ^ t % 8 = if t % 2 = 0 then 1 else 3 := fun t => by
        induction t with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ, Nat.mul_mod, ihr]
          by_cases hr0 : r % 2 = 0
          · rw [if_pos hr0, if_neg (show (r + 1) % 2 ≠ 0 by omega)]
          · rw [if_neg hr0, if_pos (show (r + 1) % 2 = 0 by omega)]
      have h3k_mod8 := h3k_all k
      have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      have h3k_odd : 3 ^ k % 2 = 1 := by
        by_cases h : k % 2 = 0
        · rw [if_pos h] at h3k_mod8; omega
        · rw [if_neg h] at h3k_mod8; omega
      have h2m : ∃ m : ℕ, 1 ≤ m ∧ 3 ^ k + 1 = 2 * m :=
        ⟨(3 ^ k + 1) / 2, by omega, by omega⟩
      rcases h2m with ⟨m, hm1, hm_eq⟩
      rw [hm_eq]
      have hlaw := (oeisA385912_two_adic_laws.2 m hm1).1
      rw [show 2 * m - 1 = 3 ^ k by omega, show 6 * m - 3 = 3 * 3 ^ k by omega] at hlaw
      have hv3 : 3 ≤ padicValNat 2 (oeisA385912 (2 * m)) := by
        by_cases hk : k % 2 = 0
        · rw [if_pos hk] at h3k_mod8
          have hdvd4 : 2 ^ 2 ∣ 25 * m - 13 := by omega
          have hv25 : 2 ≤ padicValNat 2 (25 * m - 13) :=
            (padicValNat_dvd_iff_le (p := 2) (by omega)).mp hdvd4
          have hle := sum_digits_three_mul_le (3 ^ k)
          omega
        · rw [if_neg hk] at h3k_mod8
          have hnotfib : ¬ IsFibbinary (3 ^ k) := by
            rw [show 3 ^ k = 4 * (3 ^ k / 4) + 3 by omega]
            exact not_isFibbinary_four_mul_add_three _
          have h2d := (sum_digits_three_mul_fibbinary (3 ^ k)).2 hnotfib
          omega
      exact (show 8 = 2 ^ 3 by norm_num) ▸ dvd_trans (pow_dvd_pow 2 hv3) pow_padicValNat_dvd
    rcases h8dvd with ⟨q, hq⟩
    omega
  · obtain ⟨_, _, _, ha4, _, _, _, _, _, ha10⟩ := oeisA385912_initial_values
    simp only [pow_one, show 3 + 1 = 4 by omega, show 3 ^ 2 + 1 = 10 by omega, ha4, ha10]
    norm_num
    rw [Nat.gcd_rec 288 18418392, show 18418392 % 288 = 216 by norm_num,
      Nat.gcd_rec 216 288, show 288 % 216 = 72 by norm_num,
      Nat.gcd_rec 72 216, show 216 % 72 = 0 by norm_num, Nat.gcd_zero_left]

/-- Exact attained residue set of OEIS A385912 modulo `12`: over all `n >= 1`, `a(n) mod 12`
attains precisely the seven classes `{0, 1, 3, 4, 7, 8, 9}` (witnessed by
`n = 8, 1, 5, 6, 19, 2, 11`), while the five classes `{2, 5, 6, 10, 11}` are forbidden for all
`n >= 1`. -/
theorem oeisA385912_mod_twelve_image :
    {r : ℕ | ∃ n : ℕ, 1 ≤ n ∧ oeisA385912 n % 12 = r} = {0, 1, 3, 4, 7, 8, 9} := by
  ext r
  simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hnot2 : oeisA385912 n % 4 ≠ 2 := (oeisA385912_odd_or_four_dvd hn).2
    have hnot5_11 : oeisA385912 n % 3 = 2 → oeisA385912 n % 12 = 8 := by
      intro hm3
      rcases (oeisA385912_mod_three_classification hn).1.mp hm3 with ⟨k, rfl⟩
      have h72 := oeisA385912_pow_three_succ_mod_72.1 k
      omega
    omega
  · obtain ⟨ha1, ha2, _, _, ha5, ha6, _, ha8, _, _⟩ := oeisA385912_initial_values
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨8, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨5, by omega, by omega⟩
    · exact ⟨6, by omega, by omega⟩
    · refine ⟨19, by omega, ?_⟩
      have hm4 : (oeisA385912 19 : ℤ) ≡ (-1 : ℤ) ^ isolatedHighOnes 9 [ZMOD 4] :=
        oeisA385912_fibbinary_mod_four (m := 9) (by
          rw [show (9 : ℕ) = 4 * 2 + 1 by omega, isFibbinary_four_mul_add_one_iff,
            show (2 : ℕ) = 2 * 1 by omega, isFibbinary_two_mul_iff,
            show (1 : ℕ) = 4 * 0 + 1 by omega, isFibbinary_four_mul_add_one_iff]
          exact isFibbinary_zero)
      have hiso9 : isolatedHighOnes 9 = 1 := by
        rw [show (9 : ℕ) = 4 * 2 + 1 by omega, isolatedHighOnes_four_mul_add_one,
          show (2 : ℕ) = 2 * 1 by omega, isolatedHighOnes_two_mul,
          show isolatedHighOnes 1 = 0 by simp [isolatedHighOnes, Nat.testBit_succ]]
      rw [hiso9, pow_one, Int.modEq_iff_dvd] at hm4
      have hm3 : oeisA385912 19 % 3 = 1 :=
        (oeisA385912_mod_three_classification (n := 19) (by omega)).2.mpr
          (Or.inr ⟨2, 3, by omega, by norm_num⟩)
      rcases hm4 with ⟨q, hq⟩
      omega
    · exact ⟨2, by omega, by omega⟩
    · refine ⟨11, by omega, ?_⟩
      have hm4 : (oeisA385912 11 : ℤ) ≡ (-1 : ℤ) ^ isolatedHighOnes 5 [ZMOD 4] :=
        oeisA385912_fibbinary_mod_four (m := 5) (by
          rw [show (5 : ℕ) = 4 * 1 + 1 by omega, isFibbinary_four_mul_add_one_iff,
            show (1 : ℕ) = 4 * 0 + 1 by omega, isFibbinary_four_mul_add_one_iff]
          exact isFibbinary_zero)
      have hiso5 : isolatedHighOnes 5 = 0 := by
        rw [show (5 : ℕ) = 4 * 1 + 1 by omega, isolatedHighOnes_four_mul_add_one]
        simp [isolatedHighOnes, Nat.testBit_succ]
      rw [hiso5, pow_zero, Int.modEq_iff_dvd] at hm4
      have hm3 : oeisA385912 11 % 3 = 0 := by
        obtain ⟨h2, h1⟩ := oeisA385912_mod_three_classification (n := 11) (by omega)
        have hn2 : oeisA385912 11 % 3 ≠ 2 := by
          intro hr
          rcases h2.mp hr with ⟨k, hk⟩
          rcases k with _ | _ | _ | k'
          · norm_num at hk
          · norm_num at hk
          · norm_num at hk
          · have : 27 ≤ 3 ^ (k' + 3) := by
              rw [pow_add]; have := Nat.one_le_pow k' 3 (by omega); norm_num; omega
            omega
        have hn1 : oeisA385912 11 % 3 ≠ 1 := by
          intro hr
          rcases h1.mp hr with hbad | ⟨i, j, hij, heq⟩
          · omega
          · have hj3 : j < 3 := by
              by_contra hge
              have : 27 ≤ 3 ^ j := le_trans (by norm_num)
                (Nat.pow_le_pow_right (by omega) (show 3 ≤ j by omega))
              have : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by omega)
              omega
            rcases j with _ | _ | _ | _
            · omega
            · rcases i with _ | _
              · norm_num at heq
              · omega
            · rcases i with _ | _ | _
              · norm_num at heq
              · norm_num at heq
              · omega
            · omega
        omega
      rcases hm4 with ⟨q, hq⟩
      omega

/-- Combined strict positivity and Fibbinary parity theorem for every functional-equation witness
`z` of `a(n) = -T(n + 2, n)` (`n >= 1`). -/
theorem oeisA385912_pos_and_odd_iff (n : ℕ) (z : ℤ) (hn : 1 ≤ n)
    (hz : IsOeisA385912Term n z) :
    0 < z ∧ (Odd z ↔ ∃ m : ℕ, IsFibbinary m ∧ n = 2 * m + 1) := by
  rw [(oeisA385912Series_eq_neg_diagOne.2 n z hn).mp hz]
  exact ⟨Int.natCast_pos.mpr (oeisA385912_pos_and_ratio_bounds.1 n hn),
    Int.odd_iff.trans (by
      have hmod : (oeisA385912 n : ℤ) % 2 = ((oeisA385912 n % 2 : ℕ) : ℤ) :=
        (Int.natCast_emod (oeisA385912 n) 2).symm
      have hiff : (oeisA385912 n : ℤ) % 2 = 1 ↔ oeisA385912 n % 2 = 1 := by
        rw [hmod]; omega
      exact hiff.trans (Nat.odd_iff.symm.trans (oeisA385912_odd_iff hn)))⟩

end OeisA385912

end
