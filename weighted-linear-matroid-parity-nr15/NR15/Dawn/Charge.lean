import NR15.Dawn.Follow
import NR53.TieLabMidAscentLoop
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


abbrev Job (F : Type) := EntryFrame F × Mem Bool

def ready (s : Job F) := lit s.2 s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2.1 s.1.2.2.2

def cellAt (s : Job F) (i j : ℕ) :=
  if (printed s.1.1.1).2.1 i = (printed s.1.1.1).2.1 j then 0
  else if s.1.2.2.2.1 i = s.1.2.2.2.1 j then quiet s.2 s.1.1.2 i j else 0

theorem rare (s : Job F) (k : Tide.Safe (printed (ready s)) s.2) :
    Loom.rare (page (printed s.1.1.1) s.2) (cellAt s) := by
  intro i a j b t
  have q := k.sparse _ a _ b t
  exact (rectangle_in _ a b).symm.trans q

theorem pay_lit {s : ι → Job F} (k : ∀ i, Tide.Safe (printed (ready (s i))) (s i).2)
    (l : ∀ i, (Tide.price (ready (s i)) (s i).2:ℝ) ≤ price i) : Paid F s (ready ∘ s) price := by
  have a : ∀ i, Islet.Allowed (printed (s i).1.1.1) (s i).2 (price i) :=
    fun i => ⟨⟨(k i).shape.width,(k i).shape.labels,(k i).shape.keep⟩,(Nat.cast_le.mpr (Nat.le_add_right ..)).trans (l i)⟩
  have h : Budget price := fun i => (a i).one
  have g := Fixed.var (F:=F) (X:=EntryFrame F)
  have v := Fixed.var (F:=F) (X:=EntryFrame F × ℕ)
  have y := v.fst.snd.snd
  have f := fixed_rise v.fst.fst.fst y.fst y.snd (.bit true) v.snd
  have m := g.fst.fst.fst.fst.fst.fst
  let r := fun i => (s i).1
  have b := m.fst.fst.payTab (.int 0) f r h (fun i => (a i).total)
  have u : Fixed F (fun z : (Job F × ℕ) × ℕ => cellAt z.1.1 z.1.2 z.2) := by
    unfold cellAt Repair.printed quiet
    circuit
  have d := Paid.input (F:=F) (T:=price) (a:=s)
  have c := (d.pair d.snd).seq (Tide.grid (d:=fun z : Job F => printed z.1.1.1)
      (by unfold Repair.printed; circuit) u a (fun i => rare _ (k i)))
  have t := (g.fst.fst.fst.snd.snd.get g.snd.fst).paid r h
  have p := (d.fst.seq (m.fst.paid r h)).pair ((d.fst.seq (m.snd.fst.paid r h)).pair
    (c.pair (d.fst.seq t)))
  have j := ((Fixed.int 0).pair (g.snd.snd.fst.pair g.fst.fst.fst.fst.snd.snd.snd)).paid r h
  exact (((p.pair (d.fst.seq b)).pair (d.fst.seq j)).pair d.fst.fst.fst.fst.snd).pair
    d.fst.fst.fst.snd

theorem unlit {s : ι → Cabinet F × ℕ × Middle.Segment} (u : Budget price)
    (w : ∀ i, ((printed (s i).1).1.1:ℝ) ≤ price i) :
    Paid F s (fun i => unturn (s i).1 (s i).2.1 (s i).2.2) price := by
  have v := Fixed.var (F:=F) (X:=(Cabinet F × ℕ × Middle.Segment) × ℕ)
  have f := fixed_rise v.fst.fst v.fst.snd.fst v.fst.snd.snd (.bit false) v.snd
  have g := Fixed.var (F:=F) (X:=Cabinet F × ℕ × Middle.Segment)
  have k := g.fst.fst.fst.fst.fst.fst.fst.payTab (.int 0) f s u w
  have t := (Paid.input (F:=F) (a:=s) (T:=price)).fst
  exact ((((t.fst.fst.fst.fst.pair k).pair t.fst.fst.snd).pair t.fst.snd).pair t.snd)


end NR15.Dawn
