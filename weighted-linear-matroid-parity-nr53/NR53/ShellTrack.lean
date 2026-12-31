import NR53.ShellScene
import NR53.ReelRange
import NR53.ReelBuckets
import NR53.ShellFlow

/-! All contact buckets are built once. The grade is read at one physical occurrence per live port. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}
namespace Scene
variable (s : Scene F)

section

def init : ℝ := (s.size:ℝ) + s.arcs.length

omit [DecidableEq F] in
theorem low : Budget (init (F := F)) := by
  intro i
  unfold init
  exact le_trans (by exact_mod_cast i.pos : (1:ℝ) ≤ i.size) (le_add_of_nonneg_right (by positivity))

omit [DecidableEq F] in
theorem room : ((positions s.m).length:ℝ) ≤ s.init := by
  rw [Shell.size]
  exact le_add_of_nonneg_right (by positivity)

theorem paid_size : Paid F raw size (init (F := F)) := by
  let z := Fixed.var (F := F) (X := PortData F)
  exact ((((Fixed.num 2).times z.fst.fst).inc (.num 2)).paid raw low)

theorem paid_points : Paid F raw points (init (F := F)) := by
  apply ((paid_size (F := F)).seq (paid_range low (fun _ => le_add_of_nonneg_right
    (by positivity)))).congr
  intro i
  rw [points,← show Reel.image 0 id ((positions i.m).map addr) =
    Reel.image 0 addr (positions i.m) by rw [remap];rfl,Shell.range]
  rfl

theorem paid_rank : Paid F raw rank (init (F := F)) := by
  let v := Fixed.var (F := F) (X := PortData F × ℕ)
  refine paid_scatter (I := Scene F) (D := fun i => Point i.m) (a := raw) (b := port) (g := a) (l := fun i => positions i.m)
    (f := fun _ => addr) (d := fun _ => 0) low room paid_points (.num 0)
    (v.fst.snd.fst.snd.get v.snd) (v.fst.snd.fst.fst.get v.snd) (fun _ _ _ => rfl)
    (fun i r _ => i.levels r)

theorem paid_table : Paid F raw table (init (F := F)) := by
  let v := Fixed.var (F := F) (X := (PortData F × Mem ℕ) × Arc)
  apply (Paid.input.pair paid_rank).seq
  exact buckets (k := fun i e => i.rank e.1) (l := arcs) (d := fun _ => (0,0))
    (f := fun _ => id) low (fun i => le_add_of_nonneg_left (Nat.cast_nonneg _))
    Paid.input.fst.snd.snd.snd (((Fixed.num 0).pair (.num 0)).paid _ low)
    (v.fst.snd.get v.snd.fst) (fun _ _ _ => rfl)

end

/-! A constant number of scalar operations extends a path handle. No entries are inserted for the two special positions. -/
section

abbrev Line := ℕ × Data ℕ
abbrev Lane := Mem (Opt Line)
def noneLine : Line := (0,nil 0)
def word (z : Trail m) : Line := (addr z.1,Reel.image 0 Fin.val z.2)
def lane (l : Front m) : Lane := fun i => option noneLine word (l i)
def add (m i : ℕ) (l : Data ℕ) :=
  if i < 2*m then push (Shell.port m i) l else l

theorem fixed_noneLine : Fixed F (fun _ : X => noneLine) :=
  (Fixed.num 0).pair (fixed_nil (.num 0))
theorem fixed_add {a b : X → ℕ} {l : X → Data ℕ}
    (r : Fixed F a) (i : Fixed F b) (e : Fixed F l) :
    Fixed F (fun z => add (a z) (b z) (l z)) :=
  (i.lt ((Fixed.num 2).times r)).by_test (fixed_push (fixed_port r i) e) e

theorem add_eq (x : Point m) (l : List (Fin m)) :
    add m (addr x) (Reel.image 0 Fin.val l) = Reel.image 0 Fin.val (slot x ++ l) := by
  rcases x with i|i|(_|_)
  · simp [add,addr,show i.val < 2*m by omega,Shell.port,slot,image_cons]
  · simp [add,addr,show m+i.val < 2*m by omega,Shell.port,slot,image_cons]
  · simp [add,addr,slot]
  · simp [add,addr,slot]

omit [DecidableEq F] in
theorem initial :
    lane s.first = store (fun _ => (false,noneLine)) (2*s.m) (true,2*s.m,nil 0) := by
  funext i
  by_cases h : i = 2*s.m
  · simp [h,lane,first,option,word,addr,anchor]
  · simp [lane,first,store_other _ _ h,option]

abbrev Header (F : Type) := PortData F × Data ℕ
abbrev Slice (F : Type) := Header F × ℕ × Arcs
def header : Header F := (s.raw,s.points)
def slice (n : ℕ) : Slice F := (s.header,n,s.table (s.p+n))
def rate (n : ℕ) : ℝ := (s.size:ℝ) + (s.band (s.p+n)).length

omit [DecidableEq F] in
theorem inner (n : ℕ) : (s.size:ℝ) ≤ s.rate n :=
  le_add_of_nonneg_right (by positivity)
omit [DecidableEq F] in
theorem budget (n : ℕ) : 1 ≤ s.rate n :=
  le_trans (by exact_mod_cast s.pos : (1:ℝ) ≤ s.size) (s.inner n)

omit [DecidableEq F] in
theorem fits (n : ℕ) : ((positions s.m).length : ℝ) ≤ s.rate n := by
  rw [Shell.size]
  exact s.inner n

end

end Scene

end NR53.Shell
