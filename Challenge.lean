module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Challenge: Closed Form, Diagonal Structure, and p-Adic Laws for OEIS A385912

Statement-only challenge module mirroring every public definition and exported theorem in
`OeisA385912.lean`.
-/

@[expose] public section
set_option maxSynthPendingDepth 3

namespace OeisA385912

def IsOeisA385910Series (A : PowerSeries (Polynomial ℤ)) : Prop :=
  PowerSeries.coeff 0 A = 0 ∧
    PowerSeries.coeff 1 A = 1 ∧
    A * A.subst (PowerSeries.X ^ 2 +
        2 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 2) =
      A.subst (PowerSeries.X ^ 3 +
        3 * PowerSeries.C Polynomial.X * PowerSeries.X * A ^ 3)

def IsOeisA385912Term (n : ℕ) (z : ℤ) : Prop :=
  ∀ A : PowerSeries (Polynomial ℤ), IsOeisA385910Series A →
    z = -Polynomial.coeff (PowerSeries.coeff (n + 2) A) n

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

noncomputable def oeisA385910Series : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk oeisA385910Row

noncomputable def oeisA385910 (n k : ℕ) : ℤ :=
  Polynomial.coeff (PowerSeries.coeff n oeisA385910Series) k

theorem isOeisA385910Series_oeisA385910Series : IsOeisA385910Series oeisA385910Series := by
  sorry

theorem existsUnique_isOeisA385910Series :
    ∃! A : PowerSeries (Polynomial ℤ), IsOeisA385910Series A := by
  sorry

theorem oeisA385910_eq_zero_of_le {n k : ℕ} (h : n ≤ k) : oeisA385910 n k = 0 := by
  sorry

noncomputable def oeisA385911Series : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else oeisA385910 (m + 1) 1

theorem oeisA385910_col_zero (n : ℕ) : oeisA385910 n 0 = if n = 1 then 1 else 0 := by
  sorry

theorem oeisA385911Series_functional_eq :
    oeisA385911Series =
      PowerSeries.X - oeisA385911Series.subst (PowerSeries.X ^ 2) +
        oeisA385911Series.subst (PowerSeries.X ^ 3) := by
  sorry

theorem oeisA385910_col_one (m : ℕ) (hm : 1 ≤ m) :
    oeisA385910 (m + 1) 1 =
      if m = 2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m then
        (-1 : ℤ) ^ padicValNat 2 m *
          (Nat.choose (padicValNat 2 m + padicValNat 3 m) (padicValNat 2 m) : ℤ)
      else 0 := by
  sorry

theorem sum_oeisA385910_eq_catalan (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, oeisA385910 n k = (catalan (n - 1) : ℤ) := by
  sorry

noncomputable def oeisA385910DiagSeries (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => oeisA385910 (n + 1 + m) n

noncomputable def ternaryParamSeries : PowerSeries ℤ :=
  PowerSeries.X * (PowerSeries.mk fun k => (-1 : ℤ) ^ k) ^ 3

def oeisA385912 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else (25 * n - 26) * Nat.choose (3 * n - 2) (n - 1) / (3 * (3 * n - 2))

noncomputable def oeisA385912Series : PowerSeries ℤ :=
  PowerSeries.mk fun n => (oeisA385912 n : ℤ)

noncomputable def secondSubdiagNumerPoly : Polynomial ℤ :=
  1 + 2 * Polynomial.X + 9 * Polynomial.X ^ 2 + 73 * Polynomial.X ^ 3 +
    41 * Polynomial.X ^ 4 - 189 * Polynomial.X ^ 5 + 79 * Polynomial.X ^ 6 +
    52 * Polynomial.X ^ 7 + 12 * Polynomial.X ^ 8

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

theorem oeisA385910DiagSeries_zero_eq :
    oeisA385910DiagSeries 0 = 1 + PowerSeries.X * oeisA385910DiagSeries 0 ^ 3 := by
  sorry

theorem oeisA385910_main_diag (n : ℕ) :
    (2 * n + 1 : ℤ) * oeisA385910 (n + 1) n = (Nat.choose (3 * n) n : ℤ) := by
  sorry

theorem oeisA385910DiagSeries_one_eq :
    (1 - 3 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) * oeisA385910DiagSeries 1 =
      -(PowerSeries.X * oeisA385910DiagSeries 0 *
        (1 + 2 * PowerSeries.X * oeisA385910DiagSeries 0 ^ 2) ^ 2) := by
  sorry

theorem oeisA385912_closed_forms (n : ℕ) (hn : 2 ≤ n) :
    3 * (3 * n - 2) * oeisA385912 n = (25 * n - 26) * Nat.choose (3 * n - 2) (n - 1) ∧
      (6 * n - 3) * oeisA385912 n = (25 * n - 26) * Nat.choose (3 * n - 3) (n - 1) ∧
      oeisA385912 n = Nat.choose (3 * n - 4) (n - 1) + 6 * Nat.choose (3 * n - 4) (n - 2) +
        9 * (if 3 ≤ n then Nat.choose (3 * n - 4) (n - 3) else 0) ∧
      oeisA385912 n = Nat.choose (3 * n - 2) (n - 1) + 4 * Nat.choose (3 * n - 3) (n - 2) +
        4 * (if 3 ≤ n then Nat.choose (3 * n - 4) (n - 3) else 0) := by
  sorry

theorem oeisA385912_eq_neg_subdiag (n : ℕ) (hn : 1 ≤ n) :
    -oeisA385910 (n + 2) n = (oeisA385912 n : ℤ) := by
  sorry

theorem oeisA385912Series_eq_neg_diagOne :
    oeisA385912Series = -oeisA385910DiagSeries 1 ∧
      ∀ (n : ℕ) (z : ℤ), 1 ≤ n → (IsOeisA385912Term n z ↔ z = (oeisA385912 n : ℤ)) := by
  sorry

theorem oeisA385912_initial_values :
    oeisA385912 1 = 1 ∧ oeisA385912 2 = 8 ∧ oeisA385912 3 = 49 ∧
      oeisA385912 4 = 296 ∧ oeisA385912 5 = 1815 ∧ oeisA385912 6 = 11284 ∧
      oeisA385912 7 = 70924 ∧ oeisA385912 8 = 449616 ∧ oeisA385912 9 = 2869779 ∧
      oeisA385912 10 = 18418400 := by
  sorry

theorem oeisA385912_recurrence (n : ℕ) (hn : 2 ≤ n) :
    2 * n * (2 * n + 1) * (25 * n - 26) * oeisA385912 (n + 1) =
      3 * (3 * n - 2) * (3 * n - 1) * (25 * n - 1) * oeisA385912 n := by
  sorry

theorem oeisA385912_pos_and_ratio_bounds :
    (∀ n : ℕ, 1 ≤ n → 0 < oeisA385912 n) ∧
      ∀ n : ℕ, 2 ≤ n →
        6 * oeisA385912 n < oeisA385912 (n + 1) ∧
          4 * oeisA385912 (n + 1) < 27 * oeisA385912 n := by
  sorry

theorem tendsto_oeisA385912_ratio :
    Filter.Tendsto (fun n : ℕ => (oeisA385912 (n + 1) : ℝ) / (oeisA385912 n : ℝ))
      Filter.atTop (nhds (27 / 4)) := by
  sorry

theorem oeisA385910DiagSeries_two_param :
    (1 - 2 * PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 7 *
        (oeisA385910DiagSeries 2).subst ternaryParamSeries =
      PowerSeries.X * (1 + 3 * PowerSeries.X) * (secondSubdiagNumerPoly : PowerSeries ℤ) ∧
      Polynomial.eval (1 / 2 : ℚ)
        (Polynomial.map (Int.castRingHom ℚ) secondSubdiagNumerPoly) = 375 / 32 := by
  sorry

theorem oeisA385910_second_subdiag :
    oeisA385910 3 0 = 0 ∧ oeisA385910 4 1 = 1 ∧ oeisA385910 5 2 = 7 ∧
      ∀ n : ℕ, 3 ≤ n →
        oeisA385910 (n + 3) n =
          ∑ j ∈ Finset.range n, ((j + 1 : ℤ) * (2 : ℤ) ^ j) *
            ∑ i ∈ Finset.range 10, secondSubdiagCoeff i *
              (if j + i ≤ n - 1 then (Nat.choose (3 * n - 8) (n - 1 - j - i) : ℤ) else 0) := by
  sorry

theorem oeisA385910DiagSeries_rational_param (m : ℕ) (hm : 1 ≤ m) :
    ∃ (e : ℕ) (P : Polynomial ℤ),
      (1 + PowerSeries.X) ^ e * (1 - 2 * PowerSeries.X) ^ (2 * m - 1) *
          (oeisA385910DiagSeries m).subst ternaryParamSeries =
        PowerSeries.X * (P : PowerSeries ℤ) := by
  sorry

def IsFibbinary (m : ℕ) : Prop :=
  m &&& (m >>> 1) = 0

noncomputable def fibbinarySeq (k : ℕ) : ℕ :=
  Nat.nth IsFibbinary k

def isolatedHighOnes (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter fun r =>
    m.testBit r = true ∧ (r = 1 ∨ m.testBit (r - 2) = false)).card

theorem oeisA385912_padicValNat_law {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    (p - 1) * padicValNat p (oeisA385912 n) +
        (p - 1) * padicValNat p (3 * (3 * n - 2)) +
        (Nat.digits p (3 * n - 2)).sum =
      (p - 1) * padicValNat p (25 * n - 26) +
        (Nat.digits p (n - 1)).sum + (Nat.digits p (2 * n - 1)).sum := by
  sorry

theorem oeisA385912_two_adic_laws :
    (∀ m : ℕ,
      padicValNat 2 (oeisA385912 (2 * m + 1)) + (Nat.digits 2 (3 * m)).sum =
        2 * (Nat.digits 2 m).sum) ∧
      ∀ m : ℕ, 1 ≤ m →
        padicValNat 2 (oeisA385912 (2 * m)) + (Nat.digits 2 (6 * m - 3)).sum =
          1 + padicValNat 2 (25 * m - 13) + 2 * (Nat.digits 2 (2 * m - 1)).sum ∧
          2 ≤ padicValNat 2 (oeisA385912 (2 * m)) := by
  sorry

theorem oeisA385912_mod_four_eq_choose (n : ℕ) (hn : 1 ≤ n) :
    oeisA385912 n % 4 = Nat.choose (3 * n - 2) (n - 1) % 4 := by
  sorry

theorem isFibbinary_tfae (m : ℕ) :
    (IsFibbinary m ↔ m &&& (2 * m) = 0) ∧
      (IsFibbinary m ↔ (Nat.digits 2 (3 * m)).sum = 2 * (Nat.digits 2 m).sum) ∧
      (IsFibbinary m ↔ Odd (Nat.choose (3 * m) m)) := by
  sorry

theorem oeisA385912_odd_iff {n : ℕ} (hn : 1 ≤ n) :
    Odd (oeisA385912 n) ↔ ∃ m : ℕ, IsFibbinary m ∧ n = 2 * m + 1 := by
  sorry

theorem oeisA385912_odd_iff_fibbinarySeq :
    StrictMono fibbinarySeq ∧
      Set.range fibbinarySeq = {m : ℕ | IsFibbinary m} ∧
      ∀ n : ℕ, 1 ≤ n → (Odd (oeisA385912 n) ↔ ∃ k : ℕ, n = 2 * fibbinarySeq k + 1) := by
  sorry

theorem oeisA385912_odd_or_four_dvd {n : ℕ} (hn : 1 ≤ n) :
    (Odd (oeisA385912 n) ∨ 4 ∣ oeisA385912 n) ∧ oeisA385912 n % 4 ≠ 2 := by
  sorry

theorem oeisA385912_fibbinary_mod_four {m : ℕ} (hm : IsFibbinary m) :
    (oeisA385912 (2 * m + 1) : ℤ) ≡ (-1 : ℤ) ^ isolatedHighOnes m [ZMOD 4] := by
  sorry

def IsSumTwoDistinctPow3 (s : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ s = 3 ^ i + 3 ^ j

noncomputable def sumTwoDistinctPow3Seq (k : ℕ) : ℕ :=
  Nat.nth IsSumTwoDistinctPow3 (k - 1)

theorem oeisA385912_mod_three_classification {n : ℕ} (hn : 1 ≤ n) :
    (oeisA385912 n % 3 = 2 ↔ ∃ k : ℕ, n = 3 ^ k + 1) ∧
      (oeisA385912 n % 3 = 1 ↔ n = 1 ∨ ∃ i j : ℕ, i < j ∧ 2 * (n - 1) = 3 ^ i + 3 ^ j) := by
  sorry

theorem oeisA385912_mod_three_sumTwoDistinctPow3Seq :
    StrictMonoOn sumTwoDistinctPow3Seq {k : ℕ | 1 ≤ k} ∧
      sumTwoDistinctPow3Seq '' {k : ℕ | 1 ≤ k} = {s : ℕ | IsSumTwoDistinctPow3 s} ∧
      ∀ n : ℕ, 1 ≤ n →
        (oeisA385912 n % 3 = 1 ↔
          n = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = sumTwoDistinctPow3Seq k / 2 + 1) := by
  sorry

theorem oeisA385910_signed_subdiag_mod_three {n : ℕ} (hn : 1 ≤ n) :
    (oeisA385910 (n + 2) n ≡ 1 [ZMOD 3] ↔ ∃ k : ℕ, n = 3 ^ k + 1) ∧
      (oeisA385910 (n + 2) n ≡ 2 [ZMOD 3] ↔
        n = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = sumTwoDistinctPow3Seq k / 2 + 1) := by
  sorry

theorem not_oeisA385912_literal_unsigned_mod_three :
    (¬ ∀ n : ℕ, 1 ≤ n → (oeisA385912 n % 3 = 1 ↔ ∃ k : ℕ, n = 3 ^ k + 1)) ∧
      (¬ ∀ n : ℕ, 1 ≤ n →
        (oeisA385912 n % 3 = 2 ↔
          n = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = sumTwoDistinctPow3Seq k / 2 + 1)) := by
  sorry

theorem oeisA385912_mod_nine_classification {n : ℕ} (hn : 1 ≤ n) :
    (oeisA385912 n % 9 = 1 ↔ n = 1) ∧
      (oeisA385912 n % 9 = 4 ↔ ∃ k : ℕ, n = 2 * 3 ^ k + 1) ∧
      (oeisA385912 n % 9 = 7 ↔ ∃ i j : ℕ, i + 2 ≤ j ∧ 2 * (n - 1) = 3 ^ i + 3 ^ j) ∧
      (oeisA385912 n % 9 = 8 ↔ ∃ k : ℕ, n = 3 ^ k + 1) ∧
      oeisA385912 n % 9 ≠ 2 ∧ oeisA385912 n % 9 ≠ 5 := by
  sorry

theorem oeisA385912_pow_three_succ_mod_72 :
    (∀ k : ℕ, oeisA385912 (3 ^ k + 1) % 72 = 8) ∧
      Nat.gcd (oeisA385912 (3 ^ 1 + 1) - 8) (oeisA385912 (3 ^ 2 + 1) - 8) = 72 := by
  sorry

theorem oeisA385912_mod_twelve_image :
    {r : ℕ | ∃ n : ℕ, 1 ≤ n ∧ oeisA385912 n % 12 = r} = {0, 1, 3, 4, 7, 8, 9} := by
  sorry

theorem oeisA385912_pos_and_odd_iff (n : ℕ) (z : ℤ) (hn : 1 ≤ n)
    (hz : IsOeisA385912Term n z) :
    0 < z ∧ (Odd z ↔ ∃ m : ℕ, IsFibbinary m ∧ n = 2 * m + 1) := by
  sorry

end OeisA385912

end
