import NR53.ShellUpperCost
import NR53.ReelFilter
import NR53.ShellTrace
import NR53.ShellSpine

/-! The middle pairs are found by scanning both positions of every record once. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}
namespace Scene
variable (s : Scene F)
open UMP.Shell.TreeTransfer.Twins
open NR53.Transfer

section

def middle := (positions s.m).filter (fun x =>
  decide (s.a x = s.h+1 ∧ s.a (swap x) = s.h+1))

omit [DecidableEq F] in
theorem room_upper : ((positions s.m).length:ℝ) ≤ s.time := s.room.trans s.before

theorem paid_middle :
    Paid F load (fun i : Scene F => Reel.image 0 addr i.middle) time := by
  let z := Fixed.var (F := F) (X := Load F × ℕ)
  let x := z.fst.fst.fst.fst
  let g := x.snd.fst.fst
  let h := x.fst.snd.fst.inc (.num 1)
  let a := fixed_twin x.fst.fst z.snd
  apply Reel.filter (I := Scene F) (D := fun i => i.V) (f := fun _ => addr)
    (l := fun i => positions i.m)
    (m := fun i x => decide (i.a x = i.h+1 ∧ i.a (swap x) = i.h+1))
    minimum room_upper Paid.input.fst.fst.snd (.num 0)
    (((g.get z.snd).eq h).both ((g.get a).eq h))
  intro i x _
  change (decide (i.grade (addr x) = i.h+1) &&
    decide (i.grade (twin i.m (addr x)) = i.h+1)) = _
  simp [twin_eq,i.levels]

theorem paid_center : Paid F load (fun i : Scene F => i.list 0) time := by
  let z := Fixed.var (F := F) (X := Load F × ℕ)
  let x := z.fst.fst.fst.fst
  have l (i : Scene F) : (i.middle.length:ℝ) ≤ i.time :=
    le_trans (Nat.cast_le.mpr (List.length_filter_le _ _)) i.room_upper
  have e (i : Scene F) : i.list 0 = edges addr (i.middle.map (fun v => (v,swap v))) := rfl
  simp_rw [e]
  refine Reel.map (I := Scene F) (D := fun i => i.V) (C := fun i => i.V × i.V)
    (l := middle) (d := fun _ => 0) (f := fun _ => addr) (e' := fun _ => edge addr)
    (m := fun _ v => (v,swap v))
    minimum l paid_middle ((Fixed.num 0).pair (.num 0))
    (z.snd.pair (fixed_twin x.fst.fst z.snd)) ?_
  intro i v _
  exact Prod.ext rfl (twin_eq v).symm

end

/-! Summing the upper grades. The length of the incoming page is charged to the preceding output. Disjoint grade buckets pay for every listed contact once. -/
section
open Finset

omit [DecidableEq F] in
theorem total_rise :
    ∑ i ∈ Finset.range s.span, (s.band (s.riseAt i)).length ≤ s.arcs.length := by
  have h : ((List.range s.span).map s.riseAt).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x b y c e
    simp only [List.mem_range,span] at b c
    unfold riseAt high at e
    omega
  have b := s.total h
  rw [List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at b
  exact b

theorem init_links : (s.links 0).length ≤ s.size := by
  change (Sweep.center s.a s.h).length ≤ _
  rw [Sweep.center,List.length_map]
  exact (List.length_filter_le _ _).trans (Shell.size _).le

theorem mass (n : ℕ) : (s.model n).boundSize = 3*s.size + 4*(s.band (s.riseAt n)).length := by
  change 3*(positions s.m).length + _ = _
  rw [Shell.size]
  rfl

theorem sent_bound (n : ℕ) : (s.sentEdges n).length ≤ (s.model n).boundSize := by
  unfold sentEdges Scene.step
  exact (s.model n).size (s.links n)

theorem pay_next (n : ℕ) :
    (s.links (n+1)).length ≤ (s.model n).boundSize := by
  have e := s.links_succ n
  have k (l : Origins s.m) : (Twins.pairs l).length = l.length := List.length_map _
  exact le_trans ((congrArg List.length e).trans (k _)).le
    (s.sent_bound n)

def charges (n : ℕ) := (s.links n).length + (s.model n).boundSize + 1

theorem upper_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, s.charges i) + (s.links n).length ≤
      s.size + 7*(n*s.size) + 8*(∑ i ∈ Finset.range n, (s.band (s.riseAt i)).length) := by
  induction n with
  | zero => simpa using s.init_links
  | succ n ih =>
    have q := s.pay_next n
    rw [s.mass] at q
    rw [sum_range_succ,sum_range_succ,Nat.succ_mul n s.size,charges,s.mass]
    have := s.pos
    omega

theorem total_upper : ∑ i ∈ Finset.range s.span, s.upperBill i ≤ (8:ℕ)*s.time := by
  have a := s.upper_sum s.span
  have t := s.total_rise
  have z : s.size ≤ s.span*s.size := by unfold span;rw [Nat.succ_mul];omega
  have b : ∑ i ∈ Finset.range s.span, s.charges i ≤ 8*s.units := by
    unfold units
    omega
  unfold upperBill time
  unfold charges at b
  exact_mod_cast b

end

/-! A scalar program for a page of traces of arbitrary dimension. Time is linear in the length of the oriented input list. -/
section

structure PathsJob where
  m : ℕ
  n : ℕ
  t : Paths
  l : Origins m

namespace PathsJob
def raw (i : PathsJob) := ((i.m,i.n),i.t,book addr addr i.l)
def price (i : PathsJob) : ℝ := (i.l.length:ℝ)+1
def out (i : PathsJob) := writePaths i.m i.n i.t i.l

theorem low : Budget price := by intro i; simp [price]
theorem paid : Paid F raw out price := by
  apply Reel.linear (l := l) (D := fun i => Edge (Point i.m) (Point i.m)) (d := fun _ => emptyQuad)
    (f := fun _ => code addr addr) (r := fun i => writePaths i.m i.n i.t)
    low (fun _ => le_add_of_nonneg_right zero_le_one) Paid.input.snd.snd
    (fixed_paths.paid _ low)
  let z := Fixed.var (F := F) (X := ((ℕ × ℕ) × Paths × Stream) × Quad × Paths)
  let m := z.fst.fst.fst
  let g := z.snd.fst
  let a := fixed_readPath m z.fst.fst.snd z.fst.snd.fst g.fst.fst g.fst.snd
  apply ((fixed_store2 z.snd.snd g.snd.fst g.snd.snd
    (fixed_add m g.snd.fst (fixed_add m g.snd.snd a))).paid _ (fun _ => le_rfl)).congr
  intro j
  rfl
end PathsJob

end

/-! One scan copies edge endpoints and a second scan generates the reverse orientations. -/
section

def chosen (i : Turn F) := i.1.sentEdges i.2
def env (i : Turn F) : Roster :=
  ⟨i.1.V,i.1.V,addr,addr,inj,fun _ => false,fun _ => false,fun _ => rfl,chosen i⟩

theorem fits_stream (i : Turn F) : ((chosen i).length:ℝ)+1 ≤ stepTime i := by
  have b : (chosen i).length ≤ (i.1.model i.2).boundSize :=
    (i.1.model i.2).size _
  exact add_le_add (le_trans (Nat.cast_le.mpr b) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    le_rfl

set_option maxHeartbeats 1000000

theorem paid_both : Paid F args (fun i : Turn F => book addr addr (oriented (chosen i)))
    stepTime := by
  have p := ((Fixed.bit (F := F) false).empty.paid args step_min).pair paid_stream
  exact p.seq ((Roster.both.pull env).mono fits_stream)

theorem paid_links : Paid F args (fun i : Turn F => i.1.list (i.2+1)) stepTime := by
  change Paid F args (fun i : Turn F => edges addr (Twins.pairs (chosen i))) stepTime
  exact Reel.map (I := Turn F) (D := fun i => Edge i.1.V i.1.V) (C := fun i => i.1.V × i.1.V) (l := chosen) (d := fun _ => emptyQuad) (f := fun _ => code addr addr)
    (m := fun _ z => (z.i,z.j)) (e' := fun _ => edge addr)
    step_min (fun i => (le_add_of_nonneg_right zero_le_one).trans (fits_stream i))
    paid_stream ((Fixed.num 0).pair (.num 0)) Fixed.var.snd.snd (fun _ _ _ => rfl)

end

/-! Computing the next edge list and the numerical path handles in the same charge as the sparse transfer. -/
abbrev Page := Arcs × Paths
abbrev Packet (F : Type) := UpperInput F × Paths
def page (n : ℕ) : Page := (s.list n,s.paths n)
def packet (i : Turn F) : Packet F := (args i,i.1.paths i.2)
def twice (i : Turn F) : ℝ := 2*stepTime i

theorem twice_le (i : Turn F) : stepTime i ≤ twice i :=
  le_mul_of_one_le_left (zero_le_one.trans (step_min i)) (by norm_num)

theorem twice_min : Budget (twice (F := F)) :=
  fun i => (step_min i).trans (twice_le i)

def job (i : Turn F) : PathsJob := ⟨i.1.m,i.2,i.1.paths i.2,oriented (chosen i)⟩

theorem fits_job (i : Turn F) : PathsJob.price (job i) ≤ twice i := by
  have h : (job i).l.length = 2*(chosen i).length := oriented_length _
  rw [PathsJob.price,h,twice]
  push_cast
  linarith [fits_stream i]

theorem give_job : Paid F packet (fun i : Turn F => (job i).raw) twice := by
  let z := Fixed.var (F := F) (X := Packet F)
  let m := z.fst.fst.fst.fst.fst.fst.fst
  have b := (m.pair z.fst.snd.fst).paid packet twice_min
  exact b.pair (Paid.input.snd.pair (Paid.input.fst.seq (paid_both.mono twice_le)))

theorem paid_paths : Paid F packet (fun i : Turn F => i.1.paths (i.2+1)) twice := by
  apply (give_job.seq ((PathsJob.paid.pull job).mono fits_job)).congr
  intro i
  exact (paths.eq_2 i.1 i.2).symm

theorem paid_page : Paid F packet (fun i : Turn F => i.1.page (i.2+1)) stepTime := by
  exact (Paid.input.fst.seq paid_links).pair (paid_paths.grow 2 (fun _ => by simp [twice]))

/-! One run supplies the lower searches and all upper traces. Each output edge is charged once for creation and once for reading. -/
abbrev Pages := Mem Page
abbrev StateUp := Page × Pages
abbrev Whole (F : Type) := Load F × Pages
def blank : Page := (nil (0,0),emptyPaths)
def pages (n : ℕ) : StateUp := (s.page n,tab blank n s.page)
def archive : Pages := (s.pages s.span).2
def whole : Whole F := (s.load,s.archive)

theorem archived {n : ℕ} (h : n ≤ s.h) : s.archive n = s.page n :=
  tab_in _ _ (show n < s.span from Nat.lt_succ_of_le h)

theorem fixed_blank : Fixed F (fun _ : X => blank) :=
  (fixed_nil ((Fixed.num 0).pair (.num 0))).pair fixed_paths

theorem paid_begin : Paid F load (fun i : Scene F => i.pages 0) time := by
  apply ((paid_center.pair (fixed_paths.paid _ minimum)).pair
    (fixed_blank.empty.paid _ minimum)).congr
  intro i
  refine Prod.ext ?_ ?_
  · rfl
  · funext k;simp [pages,tab]

abbrev Request (F : Type) := (Load F × ℕ) × StateUp

def ready (j : Moment F) : Request F := ((j.1.load,j.2.val),j.1.pages j.2.val)
def go_up (j : Moment F) : Turn F := (j.1,j.2.val)
def shift (j : Moment F) := stepTime (go_up j)

theorem paid_up : Paid F ready (fun j : Moment F => j.1.pages (j.2.val+1)) shift := by
  have b : Budget (shift (F := F)) := fun j => step_min (go_up j)
  let z := Fixed.var (F := F) (X := Request F)
  let d := z.snd.fst
  have h : Paid F ready (fun j => packet (go_up j)) (shift (F := F)) :=
    ((z.fst.fst.pair (z.fst.snd.pair d.fst)).pair d.snd).paid _ b
  have a := h.seq (paid_page.pull go_up)
  let v := Fixed.var (F := F) (X := Request F × Page)
  have p := v.snd.pair (v.fst.snd.snd.put v.fst.fst.snd v.fst.snd.fst)
  apply ((Paid.input.pair a).thenFixed p b).congr
  intro j
  exact Prod.ext rfl (tab_succ _ j.1.page _)

theorem paid_upper : Paid F load archive (time (F := F)) := by
  let z := Fixed.var (F := F) (X := Load F)
  have count : Paid F load span (time (F := F)) :=
    (z.fst.fst.fst.fst.snd.fst.inc (.num 1)).paid _ minimum
  exact (Paid.amortized (U := upperBill) (s := pages) minimum
    (fun i j _ => step_min (i,j)) 8 total_upper count paid_begin paid_up).snd

theorem paid_whole : Paid F raw whole (time (F := F)) :=
  paid_load.pair (paid_load.seq paid_upper)

end Scene

end NR53.Shell
