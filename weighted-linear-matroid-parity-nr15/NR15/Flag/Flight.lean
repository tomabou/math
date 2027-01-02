import NR15.Flag.Fare
import NR53.WindowOrdinary

/-! A committed trial from a ranked rectangle uses the same price edits and
the same final equality graph as the proof walk. The matrix in every
old stack frame is absent from the physical input and output. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Motion
open NR53 NR53.Branched NR53.Front NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {r p e : ℕ}
  {A : Mat F r p} {c : Fin p → ℤ} {x : Task F} {s : ℕ} {δ : ℝ}
  {v : RankedGrid F}

structure Launch (x : Task F) (s : ℕ) (v : RankedGrid F) : Prop where
  fit : ∃ (r p e : ℕ) (A : Mat F r p) (c : Fin p → ℤ), Fits A c e x
  sums : Digit.Sums (frame x)
  slot : 0 < s
  time : 0 < horizon x
  grid : Window.Stored (old x) v.1
  order : Window.Preferred (old x) v.2 (2*horizon x)

theorem Launch.sums_out (a : Launch x s v) : Digit.Sums (result x) := by
  obtain ⟨_,_,_,_,_,f⟩ := a.fit
  exact f.sums a.sums

theorem Launch.started (a : Launch x s v) :
    Extra.Prepared (axes x) (clock x) v := by
  obtain ⟨r,p,e,A,c,f⟩ := a.fit
  apply Window.prepared_start f.prepared a.grid.change a.time
  rw [prep,f.rows]
  exact a.order.change f.stored.full.ready (selected (p:=p) (e:=e) x)

theorem Launch.padded (a : Launch x s v) :
    Padding (clock x).1.1.1.1.1.2 (axes x) (top x s) (span x s) s := by
  obtain ⟨_,_,_,_,_,f⟩ := a.fit
  change Padding (height x) _ _ _ _
  have u := f.sub
  refine ⟨u,?_,?_,?_,a.slot,?_⟩ <;> simp only [top,span] <;> omega

theorem Launch.shape (a : Launch x s v) : (endAt x).1.1.1.1 = (axes x,height x) := by
  obtain ⟨_,_,_,_,_,f⟩ := a.fit
  exact f.unchanged

def request (x : Task F) (s : ℕ) (v : RankedGrid F) :=
  (input x,s,v)

def send (x : Task F) (s : ℕ) (v : RankedGrid F) :=
  arguments (clock x) (axes x) (top x s) (span x s) s v

section
variable {I : Type*} {X : I → Task F} {S : I → ℕ} {V : I → RankedGrid F}
  (d : 0 < δ) (u : ∀ i, Launch (X i) (S i) (V i))
include d u

theorem paid_send :
    Paid F (fun i => request (X i) (S i) (V i))
      (fun i => send (X i) (S i) (V i)) (fun i => bill δ (X i) (S i)) := by
  let D := fun i => bill δ (X i) (S i)
  have b : Budget D := fun i => unit (X i) d (u i).slot
  have a := Paid.input (F:=F) (a:=fun i => request (X i) (S i) (V i)) (T:=D)
  have q := a.fst.seq (paid_clock b (fun i => charge_area (X i) d (u i).slot))
  have w := Fixed.var (F:=F) (X:=((ℕ × Plan) × Digit.Bare F) × ℕ × RankedGrid F)
  have m := w.fst.snd.fst.snd.snd.fst.fst.fst.fst.fst
  have r := w.fst.fst.fst
  have s := w.snd.fst
  have y := (((Fixed.num 20).times (m.snd.inc (.num 1))).inc r).inc (s.times s)
  have z := (((Fixed.num 20).times (m.fst.inc (.num 1))).inc r).inc (s.times s)
  exact ((y.pair z).pair (m.fst.pair s)).paid _ b |>.pair (q.pair a.snd.snd)

theorem paid_land :
    ∃ W : I → Grid F, (∀ i, Window.Stored (endAt (X i)) (W i)) ∧
      Paid F (fun i => request (X i) (S i) (V i))
        (fun i => (Digit.skin (endAt (X i)),tip (X i),W i))
        (fun i => bill δ (X i) (S i)) := by
  obtain ⟨Y,k,e⟩ := Window.paid_movement d (fun i => (u i).started) (fun i => (u i).padded)
  refine ⟨fun i => (Y i).2,fun i => (e i).2.1 _,?_⟩
  let D := fun i => bill δ (X i) (S i)
  have b : Budget D := fun i => unit (X i) d (u i).slot
  have m : Paid F (fun i => request (X i) (S i) (V i)) Y D := (paid_send d u).seq k
  have a := Paid.input (F:=F) (a:=fun i => request (X i) (S i) (V i)) (T:=D)
  have w (i) : aspect (Y i).1.1.1.1.1 ≤ D i := by
    rw [(e i).1]
    change ((↑(endAt (X i)).1.1.1.1.1:ℝ)+1)*((↑(endAt (X i)).1.1.1.1.2:ℝ)+1) ≤ _
    rw [(u i).shape]
    exact charge_grid (X i) d (u i).slot
  have z := m.seq ((Window.paid_screen Y).mono w)
  have l := m.fst
  rw [show (fun i => (Y i).1) = fun i => thin (conclude (clock (X i))) from
    funext (fun i => (e i).1)] at l
  have t := (l.pair a.fst.snd.fst.snd.snd.fst.fst.snd).seq
    (paid_stop (X:=X) b (fun i => by rw [(u i).shape]; exact charge_axes _ d (u i).slot))
  rw [show (fun i => litData (Window.expose (Y i))) = fun i => tip (X i) from
    funext (fun i => (e i).2.2)] at z
  exact t.pair (z.pair m.snd)

end
end NR15.Flag.Motion

