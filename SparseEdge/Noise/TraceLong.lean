module

public import SparseEdge.Noise.TraceLongMean

@[expose] public section


/-! # The penalty for long incident lists

Two degree indicators and three Gaussian moments suffice even when the Schur error is
unbounded. The square of that error is already paid for by the mixed weight. -/
noncomputable section
set_option maxRecDepth 4096
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.TraceLaw.Noisy.Trial
open MicroLaw MicroLaw.Drift MicroLaw.Signed MicroLaw.Signed.NoisyClose Green Green.Micro Resolvent SingularValues
open MicroLaw.Balance.Site.Data (listDeg)
variable {n : ℕ} {d : ℝ≥0} {L : ℝ} (S : Trial d n L)

lemma flags_pos (Y : Fin n → Bool) : 0 ≤ flag S.l Y := by unfold flag; split <;> norm_num

lemma charge_bounds (M : Draw n S.F) (y : S.Lists) :
    0 ≤ S.charge M y ∧ flag S.l y.1.1 ≤ S.charge M y ∧ flag S.l y.2.2.1 ≤ S.charge M y ∧
    S.zA M y^100 ≤ S.charge M y ∧ S.zC M y^100 ≤ S.charge M y ∧ S.zWide M y^100 ≤ S.charge M y := by
  have u := S.flags_pos y.1.1
  have v := S.flags_pos y.2.2.1
  have a : 0 ≤ S.zA M y^100 := by positivity
  have c : 0 ≤ S.zC M y^100 := by positivity
  have w : 0 ≤ S.zWide M y^100 := by positivity
  unfold charge
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

variable {S} {M : Draw n S.F} (hM : M ∈ S.good)
include hM in
lemma short_of_charge (k : Fin (n+1)) (y : S.Lists) (h : S.charge M y < 1) :
    S.shortAt k (assemble S.F k (M,y)) L := by
  obtain ⟨-,fi,fo,a,c,w⟩ := S.charge_bounds M y
  have p {x : ℝ} (hx : x^100 ≤ S.charge M y) : x ≤ 1 := by
    by_contra! b
    exact h.not_ge ((one_le_pow₀ b.le).trans hx)
  have bit {Y : Fin n → Bool} (b : flag S.l Y ≤ S.charge M y) : wt d S.p Y^2 ≤ L-2 := by
    apply S.wt_short
    by_contra! z
    exact h.not_ge (by simpa [flag,z] using b)
  have cap := cap_both hM k y (bit fo) (bit fi) (p a) (p c)
  have s0 := σ_pos (S := S) (M := M)
  have l := S.L1
  have small : S.η ≤ S.σ M := by linarith [η_r (S := S), r_le (S := S) (M := M), S.rp]
  have t : 2*(S.η+(L-2)*(L*S.σ M))+2*(1*S.σ M) ≤ 2*L*L*S.σ M := by
    linarith [mul_le_mul_of_nonneg_right l s0.le]
  rw [shortAt, remove_assembled]
  exact ⟨cap.1.trans t, cap.2.trans t, cap_wide hM k y (bit fi) (p w)⟩

private lemma penalty_numbers {N σ v z e W : ℝ} (np : 0 < N) (big : L^1600 ≤ N) (l : 100 ≤ L)
    (sp : 0 < σ) (s : 1/N ≤ σ) (z1 : 1 ≤ z) (vz : z^100 ≤ v) (ew : e^2 ≤ W) :
    2*L^6*(4*N^2*z)^3*(1+e)/σ^2 ≤ N^18*v+W := by
  let K := 2*L^6*(4*N^2*z)^3/σ^2
  have u : 2*K ≤ N^18*v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left vz (by positivity))
    unfold K; scale [big,l,s,z1]
  have q : K^2 ≤ N^18*v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left vz (by positivity))
    unfold K; scale [big,l,s,z1]
  calc _ = K*(1+e) := by unfold K; ring
    _ ≤ _ := by linarith [sq_nonneg (K-e),sq_nonneg e]

variable (S)
set_option maxHeartbeats 700000 in
lemma long_penalty (hmom : momC 2 + momC 100 ≤ L) (k : Fin (n+1)) (M : Draw n S.F) (hM : M ∈ S.good) :
    ∃ P : S.Lists → ℝ, Integrable P S.ρ ∧ (∫ y, P y ∂S.ρ) ≤ 10/size n ∧ ∀ y, 0 ≤ P y ∧
      (let x := assemble S.F k (M,y)
       ¬ S.shortAt k x L → ∃ m : ℝ, 1 ≤ m ∧
         (S.A k x ≤ 2*m*L*S.σ M ∧ S.C k x ≤ 2*m*L*S.σ M) ∧
         2*L^6*m^3*(1+‖S.e k x‖)/S.σ M^2 ≤ P y+S.W k x) := by
  have np := size_pos n
  have n1 := one_le_size n
  have l := S.L1
  have big := S.size_le
  have sp := σ_pos (S := S) (M := M)
  have b := S.charge_paid hmom M
  refine ⟨fun y => size n^18*S.charge M y, b.finite.const_mul _, ?_, fun y =>
    ⟨mul_nonneg (by positivity) (S.charge_bounds M y).1, ?_⟩⟩
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left b.bound (by positivity)).trans (by scale [n1])
  intro x hlong
  have h : 1 ≤ S.charge M y := le_of_not_gt fun h => hlong (short_of_charge hM k y h)
  let z := max 1 (max (S.zA M y) (S.zC M y))
  have z1 : 1 ≤ z := le_max_left _ _
  have zv : z^100 ≤ S.charge M y := by
    obtain ⟨-, -, -, u, v, -⟩ := S.charge_bounds M y
    unfold z
    rcases max_choice 1 (max (S.zA M y) (S.zC M y)) with e|e
    · rw [e, one_pow]; exact h
    rw [e]
    rcases max_choice (S.zA M y) (S.zC M y) with e|e
    · rw [e]; exact u
    · rw [e]; exact v
  have bit (Y : Fin n → Bool) : wt d S.p Y^2 ≤ size n^2 := pow_le_pow_left₀ (wt_nonneg _) (S.wt_pair Y).2 2
  have cap := cap_both hM k y (bit y.2.2.1) (bit y.1.1) ((le_max_left (S.zA M y) (S.zC M y)).trans (le_max_right 1 _) : S.zA M y ≤ z)
    ((le_max_right (S.zA M y) (S.zC M y)).trans (le_max_right 1 _) : S.zC M y ≤ z)
  have small : S.η ≤ S.σ M := by linarith [η_r (S := S), r_le (S := S) (M := M), S.rp]
  have hcap : 2*(S.η+size n^2*(L*S.σ M))+2*(z*S.σ M) ≤ 2*(4*size n^2*z)*L*S.σ M := by
    have a : S.η ≤ size n^2*z*L*S.σ M := small.trans (by scale [n1,l,z1])
    have c : size n^2*(L*S.σ M) ≤ size n^2*z*L*S.σ M := by scale [n1,l,z1]
    have w : z*S.σ M ≤ size n^2*z*L*S.σ M := by scale [n1,l,z1]
    linarith [show 0 ≤ size n^2*z*L*S.σ M by positivity]
  have ep : S.η ≤ 1 := by have := S.wide; have := S.small; have := S.Rp; have := S.ηp; scale
  have inv : 1/size n ≤ S.σ M := le_trans (b := S.h)
    (one_div_le_one_div_of_le (by have := S.ηp; positivity) (mul_le_of_le_one_right np.le ep)) h_le
  refine ⟨4*size n^2*z, by scale [n1,z1], ⟨cap.1.trans hcap,cap.2.trans hcap⟩, ?_⟩
  exact penalty_numbers np big l sp inv z1 zv (le_add_of_nonneg_right (sq_nonneg _))

end SparseEdge.TraceLaw.Noisy.Trial
