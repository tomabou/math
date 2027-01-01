import WLMI.ThreadBits.ReaderGather

/-! # Every stored crossing note has a bounded row, independent of its flag -/
noncomputable section
namespace WLMI.ThreadBits.Readers
open WLMI.Model WLMI.Flow
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link Program pair vec stack opt same)
variable {K U V P X Y Z Q : Type} [Field K] [DecidableEq K] {C : Machine K}
    {ε ρ j n t u h b : ℕ}
    {I : Link U U} {D : U → Prop} {J : Link X X} {S : X → Prop}
    {H : Link Y Y} {A : Y → Prop} {W : Link Z Z} {B : Z → Prop}
    {G : Link V V} {E : Link Q Q} {F : Q → Prop} {T : Link P P} {R : P → Prop}

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {o : Site K U V ε} {i : V} {ci : Build K (fun _ : U => i) 10}
    {p : Pull K X (Tok V)} {m : Batch.Press K U V Q b ρ}

def Stored (D : U → Prop) (S : X → Prop) (F : Q → Prop) (x : Batch.Bin U X V Q) :=
  D x.1 ∧ S x.2.1 ∧ ∀ z ∈ x.2.2, Tab F z

theorem spread (s : List (Batch.Tagged V)) (rs : List Q) (xs : List (Note V Q))
    (hr : ∀ v ∈ rs, F v) (hx : ∀ v ∈ xs, Tab F v) :
    ∀ v ∈ (Batch.spread s (rs,xs)).2, Tab F v := by
  induction s generalizing rs xs with
  | nil => exact hx
  | cons v s ih =>
    rw [Batch.spread,Batch.attach]
    split
    · apply ih
      · exact fun z hz => hr z (List.mem_of_mem_tail hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · intro q e
          apply hr; cases rs <;> cases e; exact List.mem_cons_self
        · exact hx _ h
    · exact ih _ _ hr (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · intro q e; cases e
        · exact hx _ h)

theorem Device.fry (hm : Device C j I D G E F m) (i : V)
    (x : Batch.St U X V) (hx : Hold D S x) :
    Stored D S F (Batch.fry m i x) := by
  refine ⟨hx.1,hx.2,spread _ _ _ ?_ (fun _ h => by cases h)⟩
  intro q hq
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hq
  exact hm.data _ _ hx.1 a

theorem unload (i : V) (x : Batch.Bin U X V Q) (hx : Stored D S F x) :
    Tab F (Batch.unload i x).1 ∧ Stored D S F (Batch.unload i x).2 := by
  rcases x with ⟨u,y,(_|⟨z,xs⟩)⟩
  · exact ⟨(fun _ h => by cases h), hx⟩
  · exact ⟨hx.2.2 z List.mem_cons_self, hx.1,hx.2.1,
      fun a h => hx.2.2 a (List.mem_cons_of_mem _ h)⟩

theorem advance (ho : Place C I G o) (L : Laws C)
    (hp : Paid C j J S (tok G) Any p) (hm : Device C j I D G E F m) (i : V)
    (h d : ℕ) (x : Batch.Bin U X V Q) (hx : Stored D S F x) :
    Tab F (Batch.advance o p h d m i x).1 ∧ Stored D S F (Batch.advance o p h d m i x).2 := by
  unfold Batch.advance
  split
  · exact unload i _ (hm.fry i _ (hp.collect ho L h b d (x.1,x.2.1) hx.1 hx.2.1).2)
  · exact unload i x hx

end WLMI.ThreadBits.Readers
end
