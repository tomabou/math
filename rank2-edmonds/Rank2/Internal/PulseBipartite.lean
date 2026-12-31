import Rank2.Internal.PulseEdges
import Rank2.Prime.Type

/-! The exceptional bipartite type. Adding edges among vertices on the
zero side preserves primeness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}
variable {r : Fin m → K} {v : K}

def Side (W : Cells m K) (p : Fin m → Prop) :=
  ∀ ⦃i j⦄, Edge W i j → (p i ↔ ¬p j)

theorem no_center (hp : Naji.Prime (Edge W)) {p : Fin m → Prop} (hs : Side W p) :
    Cut.NoCenter W := by
  intro k h
  obtain ⟨j,e⟩ := hp.has k
  obtain ⟨l,_,hl,f⟩ := hp.other j k (hp.ne e).symm
  have h₁ := hs e
  have h₂ := hs f
  have h₃ := hs (show Edge W l k from h l hl)
  tauto

theorem classify (hw : Silent W (Support.all m)) (hp : Naji.Prime (Edge W))
    (hn : ¬Rank2.Prime.Balanced W) : Full W ∨ Half W := by
  rcases hw.pattern.split Naji.homogeneous hw.standard hp with e|e|⟨u,h⟩
  · exact (hn e).elim
  · exact .inl e
  · exact .inr (h.half hw.standard (no_center hp h.separated))

theorem half_positive (hp : Naji.Prime (Edge W)) (hs : Half W) :
    ∃ i, Positive W i := by
  have hh := hp.large
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  let k : Fin m := ⟨0,by omega⟩
  obtain ⟨j,e⟩ := hp.has k
  by_cases h : Positive W j
  · exact ⟨j,h⟩
  · exact ⟨k,(hs.separated e).mpr h⟩

theorem Includes.positive (h : Includes W D) (he : Positive W i) : Positive D i := by
  obtain ⟨j,hj⟩ := he
  exact ⟨j,h.gap hj⟩

theorem Includes.active (h : Includes W D) (he : ¬Rank2.Prime.Balanced W) : ¬Rank2.Prime.Balanced D := by
  unfold Rank2.Prime.Balanced at he
  push Not at he
  obtain ⟨i,j,hh⟩ := he
  intro hd; exact h.gap hh (hd i j)

theorem Includes.trim (h : Includes W D) (hs : Half W) (hw : Standard W) (hd : Standard D)
    (i j : Fin m) : Edge W i j ↔ Edge D i j ∧ (Positive W i ∨ Positive W j) := by
  constructor
  · intro e
    exact ⟨h.edge e,or_iff_not_imp_right.mpr (hs.separated e).mpr⟩
  rintro ⟨e,h₁⟩ hn
  have g : Far W i j := ⟨fun eq => e (by rw [eq]; exact hd.diag _),hn⟩
  rcases h₁ with hi|hj
  · exact h.gap (hs.on g hi) (hd.nogap e)
  · exact h.gap (hs.on (hw.sym g) hj) (hd.nogap (hd.back e))

theorem Includes.prime (h : Includes W D) (hs : Half W) (hw : Standard W) (hd : Standard D)
    (hp : Naji.Prime (Edge W)) : Naji.Prime (Edge D) := by
  refine ⟨fun e => hd.back e,fun i e => e (hd.diag _),hp.large,?_⟩
  intro S r
  apply hp.simple
  obtain ⟨x,y,t⟩ := r.factor
  have he (i) (hi : i ∈ S) (j) (hj : j ∈ Sᶜ) :
      Edge W i j ↔ (x i ∧ y j) ∧ (Positive W i ∨ Positive W j) := by
    rw [h.trim hs hw hd,t i hi j hj]
  by_cases u : ∃ i ∈ S, x i ∧ Positive W i
  · obtain ⟨i,hi,hx,hu⟩ := u
    apply Naji.Rectangle.of_factor (fun k => x k ∧ Positive W k) y
    intro k hk l hl
    have hv : y l → ¬Positive W l := fun hy =>
      (hs.separated ((he i hi l hl).mpr ⟨⟨hx,hy⟩,.inl hu⟩)).mp hu
    rw [he k hk l hl]
    tauto
  push Not at u
  apply Naji.Rectangle.of_factor x (fun l => y l ∧ Positive W l)
  intro k hk l hl
  have hv := u k hk
  rw [he k hk l hl]
  tauto

theorem Includes.colors (h : Includes W D) (hp : Naji.Prime (Edge W)) (hs : Half W)
    (ht : Half D) : Positive W = Positive D := by
  obtain ⟨i,hi⟩ := half_positive hp hs
  ext j
  refine Rank2.Prime.edge_induct hp (u := fun k => Positive W k ↔ Positive D k) ?_
    (i := i) (iff_of_true hi (h.positive hi)) j
  intro k l e h'
  rw [hs.separated (hp.symm e),ht.separated (h.edge (hp.symm e)),h']

theorem Includes.same (h : Includes W D) (hp : Naji.Prime (Edge W)) (hs : Half W)
    (ht : Half D) (hw : Standard W) (hd : Standard D) : Edge D = Edge W := by
  ext i j
  rw [h.trim hs hw hd,h.colors hp hs ht]
  exact ⟨fun e => ⟨e,or_iff_not_imp_right.mpr (ht.separated e).mpr⟩,And.left⟩

end Rank2.Internal.Pulse
