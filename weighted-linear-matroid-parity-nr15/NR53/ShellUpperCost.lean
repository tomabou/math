import NR53.ShellTrack
import NR53.ShellFlow
import NR53.ShellHigh

/-! A sum over distinct lower grades reads each listed contact at most once. The traversal includes the initial anchor and the last lower grade. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}

namespace Scene
variable (s : Scene F)

def span := s.h + 1
def units := s.span*s.size + s.arcs.length
def time : ℝ := s.units
def kit := (s.header,s.table)

omit [DecidableEq F] in
theorem sum_bands :
    ∑ i ∈ Finset.range s.span, (s.band (s.p+i)).length ≤ s.arcs.length := by
  have h : ((List.range s.span).map (s.p+·)).Nodup :=
    List.nodup_range.map (fun _ _ e => Nat.add_left_cancel e)
  have b := s.total h
  rw [List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at b
  exact b

omit [DecidableEq F] in
theorem sum_rates : ∑ i ∈ Finset.range s.span, s.rate i ≤ s.time := by
  have a : (∑ i ∈ Finset.range s.span, (s.size + (s.band (s.p+i)).length)) ≤ s.units := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
    exact Nat.add_le_add_left s.sum_bands _
  unfold rate time
  exact_mod_cast a

omit [DecidableEq F] in
theorem before : s.init ≤ s.time := by
  have q : s.size + s.arcs.length ≤ s.units := by
    unfold units span
    rw [Nat.add_mul,one_mul]
    omega
  unfold init time
  exact_mod_cast q

omit [DecidableEq F] in
theorem minimum : Budget (time (F := F)) := fun i => (low i).trans i.before

theorem paid_kit : Paid F raw kit (time (F := F)) :=
  ((Paid.input.pair paid_points).pair paid_table).mono before

end Scene

/-! The sender reads the current positions once, then visits only the contact list of this grade. -/
section
open NR53.Shell.Scene

section

structure Pulse (F : Type) [Field F] where
  s : Scene F
  n : ℕ
  u : Front s.m

namespace Pulse
abbrev Raw (F : Type) := Slice F × Lane
variable (i : Pulse F)

def input : Raw F := (i.s.slice i.n,lane i.u)
def cost : ℝ := i.s.rate i.n

omit [DecidableEq F] in
theorem low : Budget (cost (F := F)) := fun j => j.s.budget j.n

theorem choose :
    Paid F input (fun j => lane (j.s.localAt j.u)) (cost (F := F)) := by
  let v := Fixed.var (F := F) (X := Raw F × ℕ)
  exact paid_send (I := Pulse F) (D := fun i => i.s.V) (W := fun i => Trail i.s.m)
    (l := fun j => positions j.s.m) (f := fun _ => addr) (e' := fun _ => word)
    (b := fun j => j.s.port) (g := fun j x => j.u (addr x)) (d := fun _ => 0)
    low (fun j => j.s.fits j.n) Paid.input.fst.fst.snd
    fixed_noneLine (v.fst.fst.fst.fst.snd.fst.snd.get v.snd) (v.fst.snd.get v.snd)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

def typed : Raw F := (i.s.slice i.n,lane (i.s.localAt i.u))

def value (z : Raw F × Arc) : Opt Line :=
  if z.1.1.1.1.2.2.1 z.2.1 z.2.2 = 0 then (false,noneLine) else z.1.2 z.2.1

theorem fixed_value : Fixed F (value (F := F)) := by
  let z := Fixed.var (F := F) (X := Raw F × Arc)
  exact (((z.fst.fst.fst.fst.snd.snd.fst.get z.snd.fst).get z.snd.snd).isZero.by_test
    ((Fixed.bit false).pair fixed_noneLine) (z.fst.snd.get z.snd.fst))

theorem paid_send :
    Paid F input (fun i => lane (i.s.send i.n i.u)) (cost (F := F)) := by
  apply (Paid.input.fst.pair choose).seq
  refine Reel.paid_send (I := Pulse F) (a := typed) (D := fun _ => Arc)
    (W := fun i => Trail i.s.m) (l := fun i => i.s.band (i.s.p+i.n))
    (f := fun _ => id) (e' := fun _ => word) (b := fun _ => Prod.snd)
    (g := fun i => i.s.offer i.u) (d := fun _ => (0,0)) low
    (fun _ => le_add_of_nonneg_left (Nat.cast_nonneg _))
    Paid.input.fst.snd.snd fixed_noneLine Fixed.var.snd.snd fixed_value
    (fun _ _ _ => rfl) ?_
  intro i e _
  by_cases h : i.s.grid e.1 e.2 = 0 <;>
    simp [value,typed,slice,header,Scene.raw,Scene.offer,lane,h,option]

end Pulse

end

/-! The receiving position extends one stored trail by at most one index. The program is valid on every stored front. -/
namespace Pulse

def receive (z : Raw F × ℕ) : Opt Line :=
  let x := z.1.1.1.1
  let m := x.1.1
  let a := z.1.2 (x.2.1.2 (twin m z.2))
  if decide (x.2.1.1 z.2 = x.1.2.2 + z.1.1.2.1 + 1) && a.1 then
    (true,z.2,add m z.2 a.2.2)
  else (false,noneLine)

theorem fixed_receive : Fixed F (receive (F := F)) := by
  let z := Fixed.var (F := F) (X := Raw F × ℕ)
  let x := z.fst.fst.fst.fst
  let m := x.fst.fst
  let a := z.fst.snd.get (x.snd.fst.snd.get (fixed_twin m z.snd))
  let n := (x.fst.snd.snd.inc z.fst.fst.snd.fst).inc (.num 1)
  exact (((x.snd.fst.fst.get z.snd).eq n).both a.fst).branch
    ((Fixed.bit true).pair (z.snd.pair (fixed_add m z.snd a.snd.snd)))
    ((Fixed.bit false).pair fixed_noneLine)

omit [DecidableEq F] in
theorem receive_spec (i : Pulse F) (x : i.s.V) :
    receive (i.input,addr x) = option noneLine word (i.s.extend i.n i.u x) := by
  simp only [receive,input,slice,header,Scene.raw,i.s.levels,twin_eq,lane,Scene.extend,
    Scene.port]
  by_cases h : i.s.a x = i.s.p + i.n + 1
  · cases q : i.u (i.s.key (addr (swap x))) <;>
      simp [option,h,word,add_eq]
  · simp [h,option]

theorem paid_next :
    Paid F input (fun i => lane (i.s.next i.n i.u)) (cost (F := F)) := by
  exact Reel.paid_send (I := Pulse F) (D := fun i => i.s.V)
    (W := fun i => Trail i.s.m) (l := fun i => positions i.s.m)
    (f := fun _ => addr) (e' := fun _ => word) (b := fun _ => addr)
    (g := fun i => i.s.extend i.n i.u) (d := fun _ => 0)
    low (fun j => j.s.fits j.n) Paid.input.fst.fst.snd
    fixed_noneLine Fixed.var.snd fixed_receive (fun _ _ _ => rfl)
    (fun i x _ => i.receive_spec x)

end Pulse

end

/-! A fully charged lower tape. The table holds reached positions and a witness at every live port for each grade. -/
namespace Scene
variable (s : Scene F)

section

abbrev Records := Mem (Lane × Lane)
abbrev Kit (F : Type) := Header F × Mem Arcs
abbrev State := Lane × Records
abbrev When (F : Type) := (Kit F × ℕ) × State
def vacant : Lane := fun _ => (false,noneLine)
def record (n : ℕ) := (lane (s.front n),lane (s.contacts n))
def state (n : ℕ) : State := (lane (s.front n),tab (vacant,vacant) n s.record)
def tape := (s.state s.span).2
def load := (s.kit,s.tape)

def put (y : When F × Lane × Lane) : State :=
  (y.2.2,store y.1.2.2 y.1.1.2 (y.1.2.1,y.2.1))

theorem fixed_put : Fixed F (put (F := F)) := by
  let z := Fixed.var (F := F) (X := When F × Lane × Lane)
  exact z.snd.snd.pair (z.fst.snd.snd.put z.fst.fst.snd
    (z.fst.snd.fst.pair z.snd.fst))

abbrev Moment (F : Type) [Field F] := Tick (span (F := F))

def moment (j : Moment F) : When F := ((j.1.kit,j.2.val),j.1.state j.2.val)
def fee (j : Moment F) := j.1.rate j.2.val
def pulse (j : Moment F) : Pulse F := ⟨j.1,j.2.val,j.1.front j.2.val⟩
def after (j : Moment F) : Pulse F := ⟨j.1,j.2.val,j.1.contacts j.2.val⟩

omit [DecidableEq F] in
theorem funded : Budget (fee (F := F)) := fun _ => budget _ _

theorem body : Paid F moment (fun j : Moment F => j.1.state (j.2.val+1)) fee := by
  let z := Fixed.var (F := F) (X := When F)
  let p := z.fst.fst.fst.fst.fst.snd.snd
  have d : Paid F moment (fun j : Moment F => j.1.slice j.2.val) fee :=
    (z.fst.fst.fst.pair (z.fst.snd.pair
      (z.fst.fst.snd.get (p.inc z.fst.snd)))).paid _ funded
  have g := (d.pair (Paid.input.snd.fst)).seq (Pulse.paid_send.pull pulse)
  have u := (d.pair g).seq (Pulse.paid_next.pull after)
  apply ((Paid.input.pair (g.pair u)).thenFixed fixed_put funded).congr
  intro j
  refine Prod.ext ?_ ?_
  · rfl
  exact tab_succ _ j.1.record _

theorem start_cost : Paid F kit (fun i : Scene F => i.state 0) time := by
  let z := Fixed.var (F := F) (X := Kit F)
  let n := (Fixed.num 2).times z.fst.fst.fst.fst
  have b : Fixed F (fun _ : Kit F => vacant) := ((Fixed.bit false).pair fixed_noneLine).empty
  have c := b.put n ((Fixed.bit true).pair (n.pair (fixed_nil (.num 0))))
  apply ((c.pair (b.pair b).empty).paid _ minimum).congr
  intro i
  rw [state,front,i.initial]
  refine Prod.ext ?_ ?_
  · rfl
  · funext k; simp [tab]

theorem paid_load : Paid F raw load (time (F := F)) := by
  let z := Fixed.var (F := F) (X := Kit F)
  have count : Paid F kit span (time (F := F)) :=
    (z.fst.fst.fst.snd.fst.inc (.num 1)).paid _ minimum
  have run := Paid.amortized (U := rate) (s := state) minimum (fun i j _ => i.budget j)
    1 (fun i => by simpa using i.sum_rates) count start_cost body
  exact paid_kit.pair (paid_kit.seq run.snd)

end

/-! Reading the grade buckets, forming scalar masks and running the sparse transfer on the next page. -/
section
open UMP.Shell.TreeTransfer.Twins
open NR53.Transfer

abbrev Load (F : Type) := Kit F × Records
abbrev UpperInput (F : Type) := Load F × ℕ × Arcs
def links (n : ℕ) := Adapt.links s.a s.h s.step n
def sentEdges (n : ℕ) : Origins s.m := (s.step n (s.links n)).2.2
def list (n : ℕ) := edges addr (s.links n)
def stream (n : ℕ) := book addr addr (s.sentEdges n)
def upper (n : ℕ) : UpperInput F := (s.load,n,s.list n)
def upperBill (n : ℕ) : ℝ := ((s.links n).length:ℝ) + (s.model n).boundSize + 1

abbrev Turn (F : Type) [Field F] := Scene F × ℕ
def args (i : Turn F) := i.1.upper i.2
def stepTime (i : Turn F) := i.1.upperBill i.2
def request (i : Turn F) : Pattern.Request F := ⟨i.1.model i.2,i.1.links i.2⟩

theorem read_tape {k : ℕ} (h : k ≤ s.h) : s.tape k = s.record k :=
  tab_in _ _ (show k < s.span from Nat.lt_succ_of_le h)

theorem step_min : Budget (stepTime (F := F)) := by
  intro i
  simp [stepTime,upperBill];positivity

theorem step_size (i : Turn F) : (i.1.size:ℝ) ≤ stepTime i := by
  have z : i.1.size ≤ (i.1.model i.2).boundSize := by
    change _ ≤ 3*(positions i.1.m).length + 4*(i.1.band _).length
    rw [Shell.size,Scene.size]
    omega
  unfold stepTime upperBill
  linarith [(Nat.cast_le (α := ℝ)).mpr z, Nat.cast_nonneg (α := ℝ) (i.1.links i.2).length]

set_option maxHeartbeats 1000000 in
theorem prepare :
    Paid F args (fun i : Turn F => Pattern.initial (request i)) stepTime := by
  let z := Fixed.var (F := F) (X := UpperInput F)
  let y := z.fst.fst.fst.fst
  let m := y.fst.fst
  let d := ((Fixed.num 2).times m).inc (.num 2)
  let x := Fixed.var (F := F) (X := UpperInput F × ℕ)
  let v := x.fst.fst.fst.fst.fst
  let r := v.fst.snd.fst
  let u := v.fst.snd.snd
  let a := v.snd.fst.fst
  let b := v.snd.fst.snd
  let t := fixed_twin v.fst.fst x.snd
  let top := ((r.inc (.num 1)).inc x.fst.snd.fst)
  let q := ((Fixed.num 2).times r).inc (.num 1)
  let j := (q.dec (top.inc (.num 1))).dec u
  have p := Fixed.payTab d (.num 0) (b.get t) args step_min step_size
  have g := Fixed.payTab d (.bit false)
    (((a.get x.snd).eq (top.inc (.num 1))).both ((a.get t).eq (q.dec top))) args step_min step_size
  have l := Fixed.payTab d (.bit false)
    (((x.fst.fst.snd.get j).snd.get (b.get x.snd)).fst) args step_min step_size
  have w := (y.snd.fst.snd.pair z.fst.fst.fst.snd).paid args step_min
  let h := y.fst.snd.fst
  let c := (((Fixed.num 2).times h).inc (.num 1)).dec ((h.inc (.num 1)).inc z.snd.fst)
  have e := (y.snd.snd.fst.pair (z.fst.fst.snd.get c)).paid args step_min
  apply ((((w.pair (p.pair (g.pair l))).pair e).pair Paid.input.snd.snd)).congr
  rintro ⟨s,n⟩
  have eq := s.read_tape (k := s.index n) (by unfold index high;omega)
  change (((_,_,_,tab false s.size (fun i => ((s.tape (s.index n)).2 (s.key i)).1)),_),_) = _
  rw [eq]
  rfl

theorem paid_stream : Paid F args (fun i : Turn F => i.1.stream i.2) stepTime :=
  prepare.seq (Pattern.paid_step.pull request)

end

end Scene

end NR53.Shell
