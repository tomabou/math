import Rank2.Forest.ResponseJobs
import Rank2.Forest.Shortfall

/-!
# Issuing a complete book of simultaneous proposals
Control information such as a successful option and the addresses
of the final defect is static at a continuation. The only new arrays
kept alive are the compressed positive witnesses.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Visit
open Internal Circuit Micro Code Run Polynomial
open scoped Classical

variable {m p k d w c h t n U : ℕ} {K : Type} [Field K] {A : Wire}
    {Y : Memory m p} {o : Visit Y} {single : Bool}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {g : Gauge K} {a : A K} {x : Fin m → K} {cost : ℕ → ℕ}
    {q : Depot A m (Channel p) Unit} {Z : Code A (Point d)} {z : Fin d → K}
    {hd : 15 ≤ d} {X : Code A (Point m)} {s : Pointers Y.forest.active p}
    {D ε : ℝ} {P : ℕ[X]} {r : Inner.Catalogue d m}

structure Book (o : Visit Y) where
  short : o.first.Answers
  long : Inner.Storage Y.forest o.reply.chosen

def columns (o : Visit Y) (s : Pointers Y.forest.active p) :=
  Inner.columns Y.forest Y.cover s o.reply.chosen

abbrev Book.wire (j : o.Book) (A : Wire) := Both A j.long.wire

def issue (o : Visit Y) (s : Pointers Y.forest.active p)
    (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Depot A m (Channel p) Unit)
    (r : Inner.Catalogue d m) : Flow A (fun j : o.Book => j.wire A) :=
  (o.first.respond hd Z q.base).bind fun z =>
    (Inner.pack Z q r Y.forest o.reply.chosen (o.columns s)).bind fun y =>
      .send ⟨z,y⟩ .arg

def Issued [DecidableEq K] (o : Visit Y) (s : Pointers Y.forest.active p) (g : Gauge K)
    (c : ℕ) (hd : 15 ≤ d) (z : Fin d → K) (C : Mid m K) (R : EntryTable m p K)
    (v u : Probe p K) (a : A K) (j : o.Book) (b : j.wire A K) :=
  o.first.ready hd z (Board.place C R v u) j.short ∧
  Inner.picked g c Y.forest o.reply.chosen (o.columns s) C R a j.long b

variable [DecidableEq K] {j : o.Book} {b : j.wire A K}

theorem issued (ho : o.Valid single k C R v u) (hp : Y.Prepared C R v) (hs : s.Valid R)
    (hr : Inner.Uniform r D ε P) (hq : Delayed g q a (Board.place C R v u) x w h cost)
    (hd : 15 ≤ d) (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hc : c ≤ h) (hh : 2 ≤ h) (hw : 2 ≤ w) :
    Arrives g (o.issue s hd Z q r) a (o.Issued s g c hd z C R v u a)
      (Ballot.respondW m w + ∑ i ∈ o.reply.chosen, Inner.invoices Y.forest D ε w i)
      (max (Ballot.respondH h) (P.eval (c+h+d+m))) := by
  have hZ : Cost g Z a z 0 h := ⟨hz.weaken le_rfl (Nat.zero_le _),hg.2.mono hc⟩
  have ht := Ballot.responded hp ho.tables hd hq.base hZ hg.1 hw hh
  have he := Inner.selected (hc := Y.cover) hr hq hz hg hs hp.valid
    (fun i hi => (Ballot.target.mp (o.first.pending_target single k hi)).1) ho.poll
  refine Arrives.bind ht ?_
  rintro f _ ⟨hf,rfl⟩
  refine (Arrives.bind (v := 0) (b := 0) he ?_).weaken (by omega) (by omega)
  intro y b hy
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨hf,hy⟩

namespace Book

def jobs (j : o.Book) (s : Pointers Y.forest.active p) (hd : 15 ≤ d)
    (Z : Code A (Point d)) (X : Code A (Point m)) : List (Job (j.wire A) m (Channel p) Unit) :=
  Job.copy .fst (j.short.jobs hd Z X) ++ j.long.jobs (o.columns s) X

omit [DecidableEq K] in
theorem length (ho : o.Valid single k C R v u) :
    (j.jobs s hd Z X).length = o.demand := by
  rw [jobs,List.length_append,Job.length_copy,Ballot.Answers.length,Inner.Storage.length,
    ho.total,Nat.add_assoc]

omit [DecidableEq K] in
theorem volume (ho : o.Valid single k C R v u) :
    Job.volume (j.jobs s hd Z X) ≤ o.scale := by
  rw [jobs,Job.volume_append,Job.volume_copy]
  have hs := Ballot.Answers.volume (r := j.short) (hd := hd) (Z := Z) (X := X)
  have hl := Inner.Storage.volume (j := j.long) (f := o.columns s) (X := X)
  change _ ≤ 24236*o.volume at hl
  rw [scale,ho.total]
  omega

theorem opening (ho : o.Valid single k C R v u) (hj : o.Issued s g c hd z C R v u a j b)
    (hz : Cost g Z a z 0 c) (hx : Cost g X a x 0 t) (hu : 72708*m ≤ U)
    (hn : 2*m ≤ 2^n) (hh : t+(4*c+20)+3 ≤ h)
    {l : List (Test (Key m (Channel p) Unit))} (hl : Clear (Board.place C R v u).read l) :
    Retry.Opening Y.forest g h (Board.place C R v u) x l o.scale n U b (j.jobs s hd Z X) := by
  have hv := volume (j := j) (s := s) (hd := hd) (Z := Z) (X := X) ho
  refine ⟨hl,?_,hv,?_,hv.trans (o.scale_le.trans hu),?_⟩
  · rw [jobs,Job.footprint_append,Job.footprint_copy]
    exact joint_inside (hj.1.scope ho.tables) (Inner.Storage.scope Y.cover)
  · rw [length ho]
    exact o.demand_le.trans hn
  intro v hv
  rcases List.mem_append.mp hv with he|he
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact (hj.1.proposals hz hx (h := h) (by omega) _ hf).pull ⟨hj.2.1,le_rfl,le_rfl⟩
  · exact hj.2.proposals hx hh _ _ _ he

end Book
end Rank2.Forest.Visit
