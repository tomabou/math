import Rank2.Internal.Directory

/-! Pack the fixed points of the class map in the ordinary address
order. The complete graph below supplies just the ordering proof
for the general linear-time packing lemma. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Frag
open Rank2.Prime (Edge)

variable {K : Type} [Field K] [DecidableEq K] {m n d : ℕ}
    {g : Gauge K} {f : Fin m → Fin m} {r : Directory m}
    {o x : Fin m} {σ : Fin n → Fin m}

def roster (m : ℕ) : Code (Track m) (ListW m) :=
  .seq (.pair (identity m) (.tab fun i =>
    .seq (.pair (.atIdx .arg i) (.addr i)) (Bridge.Scene.same m))) (Packing.pack m m le_rfl)

def rosterW (m : ℕ) := m*3+m*17+(1+14*m)

theorem roster_ok (g : Gauge K) (f : Fin m → Fin m) (ho : o.val = 0) :
    ∃ (r : Directory m) (n : ℕ) (σ : Fin n → Fin m), Lists r σ ∧ Slots (Bag.heads f) σ ∧
      Cost g (roster m) f r (rosterW m) 12 := by
  have hn : Bag.Graph (fun x y : Fin m => x ≠ y) := by
    refine ⟨fun _ _ => ne_comm,fun _ h => h rfl,?_⟩
    rintro S ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i,hi,j,hj,fun h => hj (by rw [←h]; exact hi)⟩
  let p : Priority (Bag.web hn) := {
    root := o
    parent := fun _ => o
    rank := Fin.val
    inj := Fin.val_injective
    step := fun v h => ⟨by have hv : v.val ≠ o.val := mt Fin.ext h; omega,h⟩
    least := fun _ _ _ _ => by rw [ho]; omega }
  have hh := Cost.arg (low_track g f)
  have hh' := tab_mask (S := Bag.heads f) (fun i =>
    Tests.equal (hh.get i) (Cost.addr g (A := Track m) f i))
  obtain ⟨u,hu,hc⟩ := Packing.sorted (p := p) (σ := id) g (fun _ => rfl) (Bag.heads f)
  let s := slots_le (Bag.heads f)
  have hv := (identity_ok g (D := Track m) f m).pair hh'
  exact ⟨((Bag.heads f).ncard,u),_,u ∘ Fin.castLE s,⟨s,rfl,fun _ => rfl⟩,
    hu.packed.slots s rfl,(hv.seq hc).weaken (by unfold rosterW; omega) (by decide)⟩

abbrev Edit (m : ℕ) := Both (Track m) (Both (ListW m) (AddrV m))

def editAt (i : Fin m) : Code (Edit m) (AddrV m) :=
  let a : SelectV (Edit m) m := .atIdx (.seq (.seq .snd .fst) .snd) i
  let x : SelectV (Edit m) m := .seq .snd .snd
  .cond (.seq (.pair (.read .fst a) (.read .fst x)) (Bridge.Scene.same m)) x a

def edit (m : ℕ) : Code (Edit m) (ListW m) :=
  .pair (.seq (.seq .snd .fst) .fst) (.tab editAt)

def editW (m : ℕ) := m*21

def revised (f : Fin m → Fin m) (r : Directory m) (x : Fin m) : Directory m :=
  (r.1,replace f r.2 x)

theorem Lists.revised (hr : Lists r σ) (f : Fin m → Fin m) (x : Fin m) :
    Lists (Sack.revised f r x) (replace f σ x) := by
  refine ⟨hr.le,hr.count,fun i => ?_⟩
  simp only [Sack.revised,replace,hr.slots]

theorem edit_ok (g : Gauge K) (f : Fin m → Fin m) (r : Directory m) (x : Fin m) :
    Cost g (edit m) (f,r,x) (revised f r x) (editW m) 12 := by
  have h := Peek.snd (A := Track m) (B := Both (ListW m) (AddrV m)) g f (r,x)
  have hf := Cost.fst (D := Both (ListW m) (AddrV m)) (low_track g f) (r,x)
  have hr := h.left.right.cost (low_track g r.2)
  have hx := h.right.cost (h := 0) trivial
  have hi (i : Fin m) : Cost g (editAt i) (f,r,x) (replace f r.2 x i) 19 12 := by
    have ht := Tests.equal (hf.read (hr.get i)) (hf.read hx)
    refine (ht.choose (p := .seq .snd .snd) (q := _) (w' := 2) (h' := 0) ?_ ?_).weaken
      (by decide) (by decide)
    · intro he; rw [self he]; exact hx.weaken (by decide) le_rfl
    · intro he; rw [away he]; exact hr.get i
  exact ((h.left.left.cost (h := 0) trivial).pair (tab_track hi)).weaken
    (by unfold editW; omega) (by decide)

end Rank2.Internal.Sack
