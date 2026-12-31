module

public import SparseEdge.Balance.Average
public import SparseEdge.Balance.Site

@[expose] public section


/-! # The exact relations of a deletion

`S.vertex` are the statistics of the vertex 0. This file proves the fields of `Balance.Bounds` which hold without an
estimate for the law of the entries:

* the root entry X = C/(|z-e|²+AC) and the change of the trace coordinates (`root`, `incr`), from
  `Vertex/Schur`;
* the exchange identities `exch` and `exch₂`. The law of the matrix does not change if the vertices are relabelled,
  so the entry at 0 has the same mean as the trace, against every test of the traces;
* the overlap changes by O(Mν²/T) if a vertex is deleted (`trans`), by the Ward identity for the diagonal. -/
noncomputable section
open MeasureTheory Matrix Finset Real
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Resolvent
variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- The index with half the squared width. -/
def aux (α : Idx Γ) : Idx Γ := (α.1, α.2.1, true)

/-- The width of the auxiliary index. -/
lemma η_aux {α : Idx Γ} (hα : prim α) : S.η (aux α) = S.η α/√2 := by
  have : wd (aux α) = wd α/2 := by simp [wd, aux, show α.2.2 = false from hα]
  rw [η, η, this, sqrt_div (wd_bound α).1.le]; ring

open Classical in
/-- The statistics of the vertex 0. -/
def vertex : Vertex (Sample (n+1)) (Idx Γ) where
  x := S.pt
  y w := S.pt (cutBits 0 w)
  g w := S.gate (cutBits 0 w) (low 0 w) (out 0 w)
  s w := if ∀ α k, S.diag α w k ≤ S.M*S.ν then 1 else 0
  b := S.tr
  B α w := S.tr α (cutBits 0 w)
  X α w := S.diag α w 0
  A α w := S.a α (cutBits 0 w) (out 0 w).2
  C α w := S.c α (cutBits 0 w) (low 0 w)
  Θ α w := (Deletion.vertex_count S.val (S.z α.1) 0 w (S.ηp α)).choose
  full := S.overlap
  cut α β w := S.overlap α β (cutBits 0 w)
  e α w := S.mix 0 α (cutBits 0 w) (low 0 w) (out 0 w)
  v α w := S.mix 1 α (cutBits 0 w) (low 0 w) (out 0 w)

variable (w : Sample (n+1)) (α β : Idx Γ)

/-- The entry at the vertex. -/
lemma root : S.vertex.X α w =
    S.vertex.C α w/(‖S.z α.1-S.vertex.e α w‖^2+S.vertex.A α w*S.vertex.C α w) :=
  Deletion.vertex_root S.val (S.z α.1) 0 w (S.ηp α)

/-- The bound of Θ and the change of the count. -/
lemma count : |S.vertex.Θ α w| ≤ S.vertex.A α w*S.vertex.C α w ∧
    reg (S.η α) (S.Q α w)-reg (S.η α) (S.Q α (cutBits 0 w)) =
      jump (S.z α.1) (S.vertex.e α w) (S.vertex.v α w) (S.vertex.A α w*S.vertex.C α w) (S.vertex.Θ α w) := by
  have h := (Deletion.vertex_count S.val (S.z α.1) 0 w (S.ηp α)).choose_spec
  exact ⟨h.1, h.2.2⟩

/-- At a primary index the defect AC-Θ is bounded by the change of the forms under halving of the width. -/
lemma defect (hα : prim α) : |S.vertex.A α w*S.vertex.C α w-S.vertex.Θ α w| ≤
    2*((√2*S.vertex.A (aux α) w-S.vertex.A α w)*S.vertex.C α w+
      (√2*S.vertex.C (aux α) w-S.vertex.C α w)*S.vertex.A α w) := by
  have e := S.η_aux hα
  have A : S.vertex.A (aux α) w = Deletion.outer S.val (S.z α.1) 0 w (S.η α/√2) := by rw [← e]; rfl
  have C : S.vertex.C (aux α) w = Deletion.inner S.val (S.z α.1) 0 w (S.η α/√2) := by rw [← e]; rfl
  rw [abs_of_nonneg (sub_nonneg.2 ((le_abs_self _).trans (S.count w α).1)), A, C]
  exact (Deletion.vertex_count S.val (S.z α.1) 0 w (S.ηp α)).choose_spec.2.1

/-- **The change of a coordinate** is the change of the count. -/
lemma incr : (S.vertex.x w).1 α-(S.vertex.y w).1 α =
    jump (S.z α.1) (S.vertex.e α w) (S.vertex.v α w) (S.vertex.A α w*S.vertex.C α w) (S.vertex.Θ α w)/wd α := by
  have t := S.Tp; have p := S.νp; have k := (wd_bound α).1
  have e {m : ℕ} (b : Sample m) : (S.pt b).1 α = reg (S.η α) (S.Q α b)/wd α-S.T := by
    have r := ratio_reg (S.Q α b) (pow_pos p 3) t k
    change 1+(S.pt b).1 α/S.T = reg (S.η α) (S.Q α b)/_ at r
    field_simp at r ⊢
    linarith
  change (S.pt w).1 α-(S.pt (cutBits 0 w)).1 α = _
  rw [e, e, sub_sub_sub_cancel_right, ← sub_div, (S.count w α).2]

/-- A coordinate changes by O(1). -/
lemma near : |(S.vertex.x w).1 α-(S.vertex.y w).1 α| ≤ 10 := by
  have k := (width α).1
  have r := reg_deleted (S.ηp α) 0 (S.Q α w)
  rw [show deleted 0 (S.Q α w) = S.Q α (cutBits 0 w) from Deletion.bitMatrix_delete _ _ _ _] at r
  rw [S.incr, ← (S.count w α).2, abs_div, abs_of_pos (by linarith : 0 < wd α), div_le_iff₀ (by linarith)]
  linarith

/-! ### All vertices are alike -/

/-- A relabelling permutes the diagonal of the resolvent. -/
lemma diag_relabel (σ : Equiv.Perm (Fin (n+1))) (k : Fin (n+1)) : S.diag α (relabel σ w) k = S.diag α w (σ k) := by
  rw [diag, show S.Q α (relabel σ w) = (S.Q α w).submatrix σ σ by
    ext i j; simp [Q, Deletion.bitMatrix, relabel], imagDiag_submatrix _ _ _]; rfl

/-- The trace is the mean of the diagonal. -/
lemma tr_sum {m : ℕ} (b : Sample m) : S.tr α b = (∑ k, S.diag α b k)/size n := by
  have := S.ηp α; have := size_pos n
  rw [tr, ← Deletion.count_eq _ (S.ηp α)]
  change S.η α*(∑ k, S.diag α b k)/_ = _
  field_simp

/-- A test of the traces and of the cap does not see the labels. -/
lemma test_relabel (F : Pt (Idx Γ) → ℝ) (σ : Equiv.Perm (Fin (n+1))) :
    F (S.vertex.x (relabel σ w))*S.vertex.s (relabel σ w) = F (S.vertex.x w)*S.vertex.s w := by
  have h := S.νp
  have x : S.vertex.x (relabel σ w) = S.vertex.x w := by
    refine Prod.ext (funext fun α => ?_) ?_
    · have e : S.tr α (relabel σ w) = S.tr α w := by
        simp only [S.tr_sum, S.diag_relabel, Equiv.sum_comp σ (S.diag α w)]
      rw [S.tr_eq, S.tr_eq] at e
      have r := mul_left_cancel₀ (mul_pos h (sqrt_pos.2 (wd_bound α).1)).ne' e
      unfold rt ratio at r
      have := S.Tp
      field_simp at r
      exact add_left_cancel r
    · exact S.symm σ w
  have s : S.vertex.s (relabel σ w) = S.vertex.s w := by
    have : (∀ α k, S.diag α (relabel σ w) k ≤ S.M*S.ν) ↔ ∀ α k, S.diag α w k ≤ S.M*S.ν := by
      simp only [S.diag_relabel]
      exact forall_congr' fun α => (σ.surjective.forall (p := fun k => S.diag α w k ≤ S.M*S.ν)).symm
    simp only [vertex, this]
  rw [x, s]

/-- **The first exchange identity.** -/
lemma exch (F : Pt (Idx Γ) → ℝ) :
    ∫ w, F (S.vertex.x w)*S.vertex.s w*(S.vertex.X α w-S.vertex.b α w) ∂S.law = 0 := by
  have h := tilted_balance S.d (fun _ => S.T) S.T (S.z α.1) (S.η α) (fun w => F (S.vertex.x w)*S.vertex.s w)
    (fun σ w => S.test_relabel w F σ) 0
  simp only [← S.Q_eq] at h
  refine (congrArg (integral _) (funext fun w => ?_)).trans h
  rw [show S.vertex.b α w = _ from S.tr_sum α w]; rfl

/-- **The second exchange identity.** -/
lemma exch₂ (F : Pt (Idx Γ) → ℝ) :
    ∫ w, F (S.vertex.x w)*S.vertex.s w*(S.vertex.X α w*S.vertex.X β w) ∂S.law =
    ∫ w, F (S.vertex.x w)*S.vertex.s w*S.vertex.full α β w ∂S.law := by
  let f (w : Sample (n+1)) (k : Fin (n+1)) := F (S.vertex.x w)*S.vertex.s w*(S.diag α w k*S.diag β w k)
  have v (k) : ∫ w, f w k ∂S.law = ∫ w, f w 0 ∂S.law := tilted_vertex S.d (fun _ => S.T) f
    (fun σ w k => by simp only [f, S.test_relabel, S.diag_relabel]) k 0
  change _ = ∫ w, F (S.vertex.x w)*S.vertex.s w*((∑ k, S.diag α w k*S.diag β w k)/size n) ∂S.law
  simp_rw [← mul_div_assoc, mul_sum]
  mean_simp
  rw [sum_congr rfl fun k _ => v k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((n+1 : ℕ) : ℝ) = size n from rfl, mul_div_cancel_left₀ _ (size_pos n).ne']
  rfl

/-- Deletion changes the diagonal of the resolvent by O(1/(Tν³)) in the sum norm. -/
lemma diag_deleted : |S.diag α w 0|+∑ k, |S.diag α w ((0 : Fin (n+1)).succAbove k)-S.diag α (cutBits 0 w) k| ≤
    6/(S.T*S.ν^3) := by
  have t := S.Tp; have p := S.νp
  have h := diag_change 0 (S.Q α w) (S.ηp α)
  rw [show deleted 0 (S.Q α w) = S.Q α (cutBits 0 w) from Deletion.bitMatrix_delete _ _ _ _] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (S.ηp α) (by positivity)]
  linarith [(S.η_bounds α).2.1]

/-- **Deletion changes the overlap by a small amount.** -/
lemma trans (hb : ∀ α k, S.diag α (cutBits 0 w) k ≤ S.M*S.ν) (hw : ∀ α k, S.diag α w k ≤ S.M*S.ν) :
    |S.overlap α β w-S.overlap α β (cutBits 0 w)| ≤ 12*(S.M*(S.ν^2/S.T)) := by
  obtain ⟨p, m, -⟩ := S.facts
  have t := S.Tp
  have s := size_pos n
  have m0 : 0 ≤ S.M*S.ν := by positivity
  have a (α k) : |S.diag α w k| ≤ S.M*S.ν := (abs_of_nonneg (S.diag_nonneg α w (.inl k))).trans_le (hw α k)
  have b (α k) : |S.diag α (cutBits 0 w) k| ≤ S.M*S.ν :=
    (abs_of_nonneg (S.diag_nonneg α (cutBits 0 w) (.inl k))).trans_le (hb α k)
  have r (α) := S.diag_deleted w α
  rw [overlap, overlap, ← sub_div, abs_div, abs_of_pos s, div_le_iff₀ s, Fin.sum_univ_succAbove _ 0, add_sub_assoc,
    ← sum_sub_distrib, S.size_inv]
  have one (k : Fin n) : |S.diag α w ((0 : Fin (n+1)).succAbove k)*S.diag β w ((0 : Fin (n+1)).succAbove k)-
      S.diag α (cutBits 0 w) k*S.diag β (cutBits 0 w) k| ≤
      |S.diag α w ((0 : Fin (n+1)).succAbove k)-S.diag α (cutBits 0 w) k| *(S.M*S.ν)+
      |S.diag β w ((0 : Fin (n+1)).succAbove k)-S.diag β (cutBits 0 w) k| *(S.M*S.ν) := by
    rw [show ∀ x y x' y' : ℝ, x*y-x'*y' = (x-x')*y+(y-y')*x' by intros; ring]
    exact (abs_add_le _ _).trans (add_le_add (Size.mul le_rfl (a β _)) (Size.mul le_rfl (b α _)))
  calc _ ≤ |S.diag α w 0| *(S.M*S.ν)+∑ k, _ := (abs_add_le _ _).trans
        (add_le_add (Size.mul le_rfl (a β _)) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => one k)))
    _ ≤ (6/(S.T*S.ν^3)+6/(S.T*S.ν^3))*(S.M*S.ν) := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← add_assoc, ← add_mul, ← add_mul]
        gcongr
        · exact r α
        · linarith [r β, abs_nonneg (S.diag β w 0)]
    _ = _ := by field_simp; ring

end SparseEdge.MicroLaw.Balance.Site
