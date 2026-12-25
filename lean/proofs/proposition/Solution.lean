-- trureturing-ref: 6ee3379567ac4e527340b740fc717b75dc995b30
import Target
import Initial
import Val2610
import Sharp2610
import Model2616
import Sign2611
namespace OddCount
open PowerSeries YaqubiMirzavaziri62
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem assemble (start : prefixEq 7 G (PowerSeries.mk oddInitial))
    (four : ∀ k n : ℕ, 0 < k → 4 ∣ k → 2 ^ padicValNat 2 k ∣ B k (4*n+3))
    (one : ∀ k n : ℕ, k % 8 = 1 → 4 ∣ B k (4*n+3))
    (two : ∀ k n : ℕ, k % 8 = 2 → 4 ∣ B k (4*n+3))
    (five : ∀ k n : ℕ, k % 8 = 5 → 2 ∣ B k (4*n+3))
    (six : ∀ k n : ℕ, k % 8 = 6 → 8 ∣ B k (4*n+3)) :
    wishpool_target_prop := by
  intro k hk e
  obtain ⟨a,b,c,d,f,g⟩ := classes start hk
  constructor
  · intro hall
    have bound := (padicValNat_dvd_iff_le (p := 2) (A3_ne_zero start hk)).mp
      (show 2^e ∣ B k 3 from hall 0)
    split_ifs with h1 h6
    · by_cases h : k % 16 = 1
      · rw [f h] at bound
        exact bound
      by_contra! gt
      exact miss8 start k (by omega) ((pow_dvd_pow 2 (show 3 ≤ e by omega)).trans (hall 1))
    · by_cases h : k % 16 = 6
      · rw [g h] at bound
        exact bound
      by_contra! gt
      exact miss16 start k (by omega) ((pow_dvd_pow 2 (show 4 ≤ e by omega)).trans (hall 1))
    · exact bound
  · intro he n
    apply (pow_dvd_pow 2 he).trans
    split_ifs with h1 h6
    · exact one k n h1
    · exact six k n h6
    by_cases h : k % 4 = 0
    · rw [a h]
      exact four k n hk (by omega)
    by_cases h2 : k % 8 = 2
    · rw [b h2]
      exact two k n h2
    by_cases h5 : k % 8 = 5
    · rw [c h5]
      exact five k n h5
    rw [d (by omega),pow_zero]
    exact one_dvd _
end OddCount
namespace OddCount
open PowerSeries YaqubiMirzavaziri62 D5.S3.Combinatorics.PowerSeries.DyadicDilation
variable (baseOdd : ∀ n, (4:ℤ) ∣ coeff (4*n+3) G)
variable (twoBase : ∀ n, (4:ℤ) ∣ coeff (4*n+3) (G^2))
variable (sixBase : ∀ n, (8:ℤ) ∣ coeff (4*n+3) (G^6))
include sixBase
theorem fourteen (n : ℕ) : (8:ℤ) ∣ coeff (4*n+3) (G^14) := by
  apply eightStep 6 n sixBase
  intro i
  apply (coeff_reduce_eq_zero 2 _ _).mp
  have hm : reduce 2 (G^6) = expand 2 (by decide) (reduce 2 G ^ 3) := reduce_lift_mul G 0 0 3
  rw [hm]
  exact coeff_expand_of_not_dvd 2 _ _ (by omega)

theorem all6 (k n : ℕ) (hk : k % 8 = 6) : 8 ∣ B k (4*n+3) := by
  have h : (8:ℤ) ∣ coeff (4*n+3) (G^k) := by
    by_cases a : k % 16 = 6
    · rw [show k = 16*(k/16)+6 by omega]
      exact incr 2 _ 6 n sixBase
    rw [show k = 16*(k/16)+14 by omega]
    exact incr 2 _ 14 n (fourteen sixBase)
  rw [← Bcoeff] at h
  exact_mod_cast h

omit sixBase in
include twoBase in
theorem all2 (k n : ℕ) (hk : k % 8 = 2) : 4 ∣ B k (4*n+3) := by
  have h := incr 1 (k/8) 2 n twoBase
  rw [show 2^(1+2)*(k/8)+2 = k by omega,← Bcoeff] at h
  exact_mod_cast h

omit sixBase
include baseOdd
theorem firstBase (i : ℕ) : (4:ℤ) ∣ coeff (4*i+3) (G^1) := by
  rw [pow_one]
  exact baseOdd i

theorem all1 (k n : ℕ) (hk : k % 8 = 1) : 4 ∣ B k (4*n+3) := by
  have h := incr 1 (k/8) 1 n (firstBase baseOdd)
  rw [show 2^(1+2)*(k/8)+1 = k by omega,← Bcoeff] at h
  exact_mod_cast h

theorem all5 (k n : ℕ) (hk : k % 8 = 5) : 2 ∣ B k (4*n+3) := by
  have h := incr 0 (k/4) 1 n (fun i => dvd_trans (by decide : (2:ℤ) ∣ 4) (firstBase baseOdd i))
  rw [show 2^(0+2)*(k/4)+1 = k by omega,← Bcoeff] at h
  exact_mod_cast h


include twoBase sixBase in
theorem finish : wishpool_target_prop :=
  assemble startG all4 (all1 baseOdd) (all2 twoBase) (all5 baseOdd) (all6 sixBase)
end OddCount
open OddCount
open D5.S3.Combinatorics.Partitions.DesignatedSummands
open D5.S3.Arith.ModularForms.DesignatedSummandEtaDissection
theorem wishpool_solution : wishpool_target_prop :=
  finish baseOdd (twoBase H E W odd_square W_support)
    (sixBase F H E W FH odd_eq odd_square W_support)
