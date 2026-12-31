import NR53.TwinPaid
import NR53.ReelIndex

/-! Projection of a physical edge stream to slots, with a reverse index for both orientations. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}

structure Link where
  T : Type
  U : Type
  C : Type
  [de : DecidableEq C]
  c : C → ℕ
  t : T → ℕ
  u : U → ℕ
  inj : Function.Injective c
  slot : U → C
  map : Mem ℕ
  eq : ∀ v, map (u v) = c (slot v)
  l : List (Edge T U)
attribute [instance] Link.de

abbrev Back := Mem (Mem (Opt Quad))
abbrev Source := Mem ℕ × Stream

namespace Link
variable (s : Link)
def raw : Source := (s.map,book s.t s.u s.l)
def price : ℝ := (s.l.length:ℝ)+1
def kept := Twins.project s.slot s.l
def list := oriented s.kept
def result := edges s.c (published s.slot s.l)
def index (l : List (Edge s.T s.U)) : Back :=
  encode2 s.c (false,emptyQuad) (fun v => option emptyQuad (code s.t s.u)
    (Twins.lookup s.slot l v))
def back := s.index s.list
def roots (z : Source × Quad) : Arc := (z.1.1 z.2.2.1,z.1.1 z.2.2.2)
def keep (z : Source × Quad) := !decide ((roots z).1 = (roots z).2)

theorem fixed_roots : Fixed F roots := by
  let v := Fixed.var (F := F) (X := Source × Quad)
  exact (v.fst.fst.get v.snd.snd.fst).pair (v.fst.fst.get v.snd.snd.snd)

theorem fixed_keep : Fixed F keep :=
  ((fixed_roots.fst.eq fixed_roots.snd).neg)

theorem low : Budget price := fun _ => by simp [price]

theorem kept_cost : Paid F raw (fun i => book i.t i.u i.kept) price := by
  let m := fun i : Link => fun e : Edge i.T i.U =>
    if decide (i.slot e.i ≠ i.slot e.j) then some e else none
  have h : Paid F raw (fun i => book i.t i.u (i.l.filterMap (m i))) price := by
    apply Reel.filterMap (l := l) (m := m) (f := fun i => code i.t i.u)
      (e' := fun i => code i.t i.u) (d := fun _ => emptyQuad)
      low (fun i => by simp [price]) Paid.input.snd fixed_emptyQuad fixed_keep Fixed.var.snd
    intro i e _
    by_cases z : i.slot e.i = i.slot e.j <;>
      simp [m,keep,raw,roots,code,i.eq,i.inj.eq_iff,z]
  apply h.congr
  intro i
  unfold kept Twins.project
  congr 1
  induction i.l with
  | nil => rfl
  | cons e l ih =>
    rw [List.filterMap_cons,ih]
    by_cases u : i.slot e.i = i.slot e.j <;> simp [m,u]

theorem count : (s.kept.length:ℝ) ≤ s.price := by
  have b : s.kept.length ≤ s.l.length := List.length_filter_le _ _
  unfold price; linarith [(Nat.cast_le (α := ℝ)).mpr b]

theorem paid_result : Paid F raw result price := by
  apply Reel.map (l := kept) (d := fun _ => emptyQuad) (f := fun i => code i.t i.u)
    (m := fun i e => (i.slot e.i,i.slot e.j)) (e' := fun i => edge i.c)
    (y := (0,0)) low count kept_cost ((Fixed.num 0).pair (.num 0)) fixed_roots
  intro i e _
  simp [roots,raw,code,i.eq,edge]

end Link

end NR53.Transfer
