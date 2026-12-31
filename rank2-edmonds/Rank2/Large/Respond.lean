import Rank2.Large.UpdatePoint

/-! The observable branch of a search either supplies a new moved
set and an increased rank, or pays the current row panel. The upper
bound in the second branch only needs the remaining panel payments. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}
  {Q : Matrix t.Z t.Y K} {S : Finset (Fin m)} {o : Option (Finset (Fin m))}

def Paid (P : Program d m s q c I J C U B) (D : Instance m I J K)
    (y : History m s q I J B K) (i : Fin c) :=
  LeftCost (Chunks.part P.chunks i D.L) (Layers.common y.levels) P.maximum

def Result (P : Program d m s q c I J C U B) (M : Label m C) (g : Gauge K) (b : ℕ)
    (D : Instance m I J K) (i : Fin c) (j : ℕ) (x : Fin m → K) (t : Control m s I J C U K)
    (y : History m s q I J B K) (x' : Fin m → K) : Option (Finset (Fin m)) → Prop
  | none => x' = x ∧ Paid P D y i ∧ ((∀ k, Paid P D y k) → response D.L D.C D.R M.S ≤ P.rate)
  | some W => t.W ⊆ W ∧ Position D M.S W x' g b (j+1) P.batchSize

def respond (P : Program d m s q c I J C U B) (v : View m I J C U) :
    Option (Finset (Fin m)) → Flow (Screen d m s q I J C U B v) (Desk d m s q I J C U B)
      (Option (Finset (Fin m)))
  | none => Flow.exec .fst none
  | some S => ((combine v.W S).post (fun _ => updatePoint P v S)).map some

omit [Fintype B] [Online.Address B] in
theorem respond_ok (he : Equipped P M g b z D A)
    (ht : t.Sound P M g b D A i) (hx : Position D M.S t.W x g b j P.batchSize)
    (hc : t.site.W.card ≤ P.maximum) (hy : y.Sound P g b D t)
    (hw : Window D t.site t.W x t.front t.back Q)
    (hr : (D.atSite t.site t.back x Q).Ready g (P.currentBound b) P.n)
    (hf : Found P D i x t y Q o) :
    ∃ x' o', Result P M g b D i j x t y x' o' ∧
      Flow.Holds (respond P t.toView o) (height g) (screen P z D i x t y Q)
        (desk P z D i x' t y) o' (m*26 + pointCost P) (pointPeak P b) := by
  cases o with
  | none =>
    rw [Found,Site.Discovered] at hf
    refine ⟨x,none,⟨rfl,Chunks.paid ht.patch (Measure.final_panel hf) hc,?_⟩,?_⟩
    · intro h
      exact hw.finish hx.sub ht.groups.sub (ht.independent he) hy.levels (Chunks.combine h)
        he.fits.deep he.fits.total hc (ht.drop hc)
    · rw [respond]
      exact Flow.Holds.weaken (Flow.exec_spec (w := 0) (b := 0) ⟨rfl,le_rfl,le_rfl⟩ none)
        (Nat.zero_le _) (Nat.zero_le _)
  | some S =>
    obtain ⟨x',hx',h⟩ := updatePoint_ok he ht hx hw hr hf
    have h₀ := ((combine_ok t.W S g (E := Screen d m s q I J C U B t.toView)
      (screen P z D i x t y Q)).post (f := fun _ => updatePoint P t.toView S) h).map some
    rw [Nat.zero_max] at h₀
    exact ⟨x',some (t.W ∪ S),⟨subset_union_left,hx'⟩,h₀⟩

end Rank2.Large.Trial
