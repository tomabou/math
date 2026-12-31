import Rank2.OnlineSecant.Split

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

variable [Address I] [Fintype I] {x : Frame m} {D : Halves m} {f : I → Bool}

def narrowed (x : Frame m) (u b : Support m) :=
  let a := fill fun i => Run.step (if b i then x.src.table.get i else none) 24
  let v := frame ⟨u,a.val⟩
  Run.step v.val (a.work+v.work+48)

def sectionMap (σ : I ↪ Fin m) (P : I → Prop) :=
  (Function.Embedding.subtype P).trans σ

theorem restrict_ok (h : Valid x σ G) (u b : Support m) (P : I → Prop)
    [DecidablePred P] (hp : ∀ i, b (σ i) = true ↔ P i) :
    Post (narrowed x u b) (1300*m+600) 0
      (fun z => Valid z (sectionMap σ P) (⟨u,fun i => G.edge i.val⟩ : Node m (Subtype P))) := by
  let z := fun i => Run.step (if b i then x.src.table.get i else none) 24
  have hf := fill_ok (f:=z) (w:=24) (b:=0)
    (P:=fun i v => v = if b i then x.src.table.get i else none)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  let g : Node m (Subtype P) := ⟨u,fun i => G.edge i.val⟩
  have he : ExactScene ⟨u,(fill z).val⟩ (sectionMap σ P) g := by
    refine ⟨h.exact.aligned.reduce P,rfl,?_,?_⟩
    · intro i
      change ((fill z).val.get i).isSome = _ ↔ _
      rw [hf.val]
      constructor
      · intro hh
        split at hh
        · next hi =>
          obtain ⟨j,rfl⟩ := (h.exact.live i).mp hh
          exact ⟨⟨j,(hp j).mp hi⟩,rfl⟩
        · contradiction
      · rintro ⟨⟨j,hj⟩,rfl⟩
        change (if b (σ j) then x.src.table.get (σ j) else none).isSome = _
        rw [ite_eq_left ((hp j).mpr hj),h.exact.read];rfl
    · intro i
      change (fill z).val.get (σ i.val) = _
      rw [hf.val,ite_eq_left ((hp _).mpr i.property),h.exact.read]
  have hr := frame_ok he
  refine ⟨hr.val,?_,le_rfl⟩
  exact (Nat.add_le_add_right (Nat.add_le_add hf.work hr.work) 48).trans
    (by unfold UniformDense.fillW;omega)

abbrev leftMap (σ : I ↪ Fin m) (f : I → Bool) := sectionMap σ (fun i => f i = true)
abbrev rightMap (σ : I ↪ Fin m) (f : I → Bool) := sectionMap σ (fun i => ¬f i = true)

theorem left_ok (h : Valid x σ G) (a : Sections D G) (b : Support m)
    (hb : ∀ i, b (σ i) = f i) :
    Post (narrowed x D.lo b) (1300*m+600) 0 (fun z => Valid z (leftMap σ f) (G.left f)) := by
  rw [a.lo]
  exact restrict_ok h _ b _ (fun i => by rw [hb])

theorem right_ok (h : Valid x σ G) (a : Sections D G) (b : Support m)
    (hb : ∀ i, b (σ i) = f i) :
    Post (narrowed x D.hi (fun i => !(b i))) (1300*m+600) 0
      (fun z => Valid z (rightMap σ f) (G.right f)) := by
  rw [a.hi]
  exact restrict_ok h _ _ _ (fun i => by simp [hb])

end Rank2.OnlineSecant

