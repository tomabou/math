import FastLDMI.Weir.Query

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Weir
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j : U} {x y : U → K} {g f : V → K} {v : V} {s t d a : Finset V}
    {A X Y : Site V K} {c N b n b' n' : ℕ} {z : Bool} {p : V}
    {C : Context U V K} {L M : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K} {T W : Folio U V K}
    {J : List U} {r : Record U K}

variable {w : Bridge C s f A t z} {j₀ : Tail C f A t a}
    {h : Correct C A L} {k : Correct C (full t f p) M}

variable {v₀ : Axis V} {o : Option (Pull V)} {w₁ : Carries C A L T c (v₀.len+1) b n}
  {w₂ : Carries C (full t f p) M W c (v₀.len+1) b' n'}
  {ch : 100 ≤ c} {bh : 1 ≤ b} {nh : 1 ≤ n}

variable {v₁ : Draw a (c*b'*(v₀.len+1)) o}

variable {room : Fintype.card U ≤ v₀.len}
    {pins : TJ.Sparse C.hub C.form s C.dummy C.mate}
    {wn : n' ≤ 10*(v₀.len+1)}


namespace Bridge
include w

theorem compatible (pins : TJ.Sparse C.hub C.form s C.dummy C.mate) :
    TJ.blank (TJ.erased C.dummy C.mate t) (C.form A.pivot) := by
  intro i v
  obtain ⟨k,d,u⟩ := mem_filter.mp v
  by_contra e
  have y : C.form i A.pivot ≠ 0 := by rw [w.left.alt.skew];exact neg_ne_zero.mpr e
  have q := pins.row _ (w.tail k) d A.pivot (w.head w.here.mem) y
  exact disjoint_left.mp w.split.disjoint w.here.mem (q.symm ▸ u)

include w₁ w₂ ch bh nh

theorem carries (j₀ : Tail C f A t a) (v₁ : Draw a (c*b'*(v₀.len+1)) o) :
    Carries C (full s f p) (weave z a L M) (make v₀ z o T W).val c (v₀.len+1)
      (amount b b') (queries n n') := by
  simp only [make,Lagoon.pack,Pulse.bind_val,Pulse.ref_val,Pulse.test_val]
  refine ⟨w.correct (h:=w₁.toCorrect) (k:=w₂.toCorrect) (j₀:=j₀),
    thin (w₁:=w₁) (w₂:=w₂),?_,items_ok (w₁:=w₁) (w₂:=w₂) (ch:=ch) (bh:=bh) (v₁:=v₁),quick_ok (w₁:=w₁) (w₂:=w₂) (ch:=ch) (bh:=bh),
    fun _ => w.query (w₁:=w₁) (w₂:=w₂) (ch:=ch) (bh:=bh) (nh:=nh) (j₀:=j₀) (v₁:=v₁)⟩
  rw [w₁.rods,w₂.rods]
  rfl

include room wn pins
theorem joined :
    ∃ a, Carries C (full s f p) (weave z a L M) (join v₀ z C.form A T W).val
      c (v₀.len+1) (amount b b') (queries n n') ∧
      (join v₀ z C.form A T W).time ≤ 15*c*(v₀.len+1) := by
  obtain ⟨q,y⟩ := w₂.ask _ (w.compatible pins)
  obtain ⟨a,j,x⟩ := expose _ q
  refine ⟨a,w.carries (w₁:=w₁) (w₂:=w₂) (ch:=ch) (bh:=bh) (nh:=nh) j x,?_⟩
  have v := items_le (w₁:=w₁) (W:=W) (o:=(W.raw (C.form A.pivot)).val) room
  have l := Nat.mul_le_mul_left c wn
  have e := Nat.mul_le_mul_right v₀.len ch
  simp only [join,make,Lagoon.pack,Pulse.bind_time,Pulse.ref_time,Pulse.read,Pulse.ref_val,
    Pulse.bind_val,Pulse.test_time,ite_self,Pulse.join]
  ring_nf at l e ⊢;omega

end Bridge


end
end FastLDMI.Weir
