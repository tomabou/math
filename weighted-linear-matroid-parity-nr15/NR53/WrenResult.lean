import NR53.LarkResult
import NR53.LarkHead

/-! Produce both directories, the deduplicated set of edits, and the first active member in each group. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}
variable {k₅ k₆ k₇ M₀ M₁ M₂ i₄ : ℕ} {z₀ : Layers} {b₈ : SplitState}
variable {ρ₁ ρ₂ : Fin n → ℕ} {p₁ p₂ : Mem ℕ} {q₁ q₂ : Mem ℕ} {k₈ : Fin n}
  {j₁ j₂ : Fin n} {v₈ : Reserve.Shelf}

abbrev LastStep := Ending × Mem ℕ
abbrev Rosters := Layers × Reserve.Shelf × Mem ℕ

def collected (z : Ending) := pendingEdits (z,newLabels z)

def headEntry (z : LastStep) : TipInput :=
  ((z.1.1.2.1.1,(afterRun z.1).1.1),z.2,z.1.2.2.1.1,(collected z.1).1)

def conclude (z : LastStep) : Rosters :=
  (afterRun z.1,collected z.1,tipOut (headEntry z))

def lastFee (z : LastStep) := costAfter z.1

theorem paid_conclude : Paid F id conclude lastFee := by
  have a := Paid.input (F:=F) (a:=id (α:=LastStep)) (T:=lastFee)
  have b := a.fst.seq ((paid_after (F:=F)).pull (Prod.fst (β:=Mem ℕ)))
  have m := a.fst.seq ((paid_pending (F:=F)).pull (Prod.fst (β:=Mem ℕ)))
  have c : Paid F id headEntry lastFee :=
    (a.fst.fst.snd.fst.fst.pair b.fst.fst).pair
      (a.snd.pair (a.fst.snd.snd.fst.fst.pair m.fst))
  apply b.pair
  apply m.pair
  apply c.seq
  apply (paid_tipOut.pull headEntry).grow 2
  intro i
  have p := (Nat.cast_le (α:=ℝ)).mpr (pending_bound i.1)
  have q : 1 ≤ (afterFee i.1:ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
  change (((pendingEdits (i.1,newLabels i.1)).1.1+1:ℕ):ℝ) ≤ (2:ℕ)*(afterFee i.1:ℝ)
  push_cast
  linarith

theorem conclude_program (F : Type) [Field F] [DecidableEq F] :
    ∃ C : ℕ, Computes F conclude (fun z => C*afterFee z.1) := by
  obtain ⟨p,C,t⟩ := paid_conclude (F:=F)
  exact ⟨C,p,fun z => ⟨(t z).1,by exact_mod_cast
    (show ((p.run z).2:ℝ) ≤ C*(afterFee z.1:ℝ) from (t z).2)⟩⟩

/-! Every address in the computed edit cover is in range, and only the three billed lists contribute. -/
section

include y in
theorem Scanned.collected_axes (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (q : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) (z : Layers) (g : Log.Book)
    (a : LiveGroups w.childHub b₈.1) (d : ListsAxes b₈.2 (splitting w))
    (h : RoutesFor w y b₃ tables) :
    ListsAxes (collected (finishInput w z b₈ g (c.changesAt s roots) tables))
      (allEdits w y (c.changesAt s roots)) := by
  have f := front_axes (n:=n) (simple_changes c s roots) (fun _ e => p.front_bound y r q b e)
  exact join_lists d (a.combine y h).2 f

end

/-! The combined output can be used directly at the next opening. -/
section

include y in
theorem Scanned.roster_spec (v : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (q : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card)
    (o : Regime w z₀) (a : LiveGroups w.childHub b₈.1)
    (d : ListsAxes b₈.2 (splitting w)) (h : RoutesFor w y b₃ tables)
    (f : Funded c y d₀ C M' K g s τ) (p : Denotes x n ζ)
    (t₀ : Ordered n x) (g₀ : Held.Frame F) (i₅ : i₄ ≤ D'*(areaCost w+1))
    (p₀ : w.HeadsAt c.ρ tips) {p₁ : Code F LastStep Rosters}
    (b₁ : ∀ z, (p₁.run z).1 = conclude z ∧ (p₁.run z).2 ≤ E'*afterFee z.1) :
    let z := p₁.run (finishInput w z₀ b₈ g (c.changesAt s roots) tables,tips)
    Regime y z.1.1 ∧ ListsAxes z.1.2.1 (allEdits w y (c.changesAt s roots)) ∧
      y.HeadsAt (w.nextOrder y d₀) z.1.2.2 ∧
      GroupFund c y d₀ C (M'+(D'+E'*3)) (K+(D'+E'*3))
      (D'+E'*3) g s (i₄+(τ+z.2)) := by
  have l := v.after_valid y r q b o a d h (f.activeLog y)
  have e := v.collected_axes y r q b z₀ g a d h
  dsimp only
  rw [(b₁ _).1]
  refine ⟨l,e,?_,?_⟩
  · obtain ⟨_,u,_⟩ := f
    exact v.next_heads y p₀ o.1.toFiled l.1.toFiled u e (fun _ m => edit_pins y m)
      (fun _ m => v.edit_active y r q m)
  apply f.groups y b p t₀ g₀ i₅
  rw [mul_assoc E']
  exact (b₁ _).2.trans (Nat.mul_le_mul_left E' (v.after_price y r roots z₀ a d h g))

end

/-! Specification of the next directory, order, and carried tables for the sparse event. -/
def RosterOutput (h : Opening c tips roots)
    (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (read : Peek F) (C M K A L : ℕ) (o : (Hits F × Rosters) × ℕ) :=
  let a := o.1.1
  let z := a.1.1.1
  let s := z.1.1
  ∃ v T t e j m l, Scanned h.beginAt s v T t e j m l ∧
    z.2 = (c.drawer s,c.bestList s) ∧
    GroupFund c y v C M K A z.1.2.1 s o.2 ∧ Regime y o.1.2.1 ∧
    ListsAxes o.1.2.2.1 (allEdits w y (c.changesAt s roots)) ∧
    y.HeadsAt (w.nextOrder y v) o.1.2.2.2 ∧
    RoutesFor w y c.chart.2.1 a.2 ∧ ShearsFor y a.1.2 ∧
    a.1.1.2.1 = c.changesAt s roots ∧ Flips w.ranksIn y.ranksIn a.1.1.2.2 ∧
    y.Memorized (w.nextOrder y v) c.award (c.slim s) ∧
    y.PeakPins c.award (c.slim s) (c.selectedPins s) ∧
    ∀ i : Fin n, let a := read.run (z.2,i.val)
      a.1 = (c.slim s i.val,c.selectedPins s i.val) ∧ a.2 ≤ L*c.speed

/-! The old head table is shared between the original scan and the final sparse update. -/
def giveTips (F : Type) : Code F (FinalStep F) (Mem ℕ) :=
  .seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .snd .fst))))

def linkPass (a : Code F (StartParts F) (SplitState × Packet F))
    (p : Code F (Packet F) (Hits F)) (b : Code F LastStep Rosters) :
    Code F (StartParts F) (Hits F × Rosters) :=
  (.pair .id a : Code F (StartParts F) _).seq
    ((Code.pair (.pair .fst (.seq .snd .fst)) (.seq .snd (.seq .snd p))).seq
      (.pair .snd (.seq (.pair (carriage F) (giveTips F)) b)))

theorem linkPass_run (a : Code F (StartParts F) (SplitState × Packet F))
    (p : Code F (Packet F) (Hits F)) (b : Code F LastStep Rosters) (z : StartParts F) :
    let d := a.run z
    let v := p.run d.1.2
    let t := b.run (sending ((z,d.1.1),v.1),z.1.2.2.1)
    (linkPass a p b).run z = ((v.1,t.1),d.2+(v.2+t.2)) := by
  simp only [linkPass,Code.run,carriage,giveTips,sending,zero_add]

theorem link_pass (k : c.chart = litData (hopBack x).1.1)
    {a : Code F (StartParts F) (SplitState × Packet F)}
    {d₁ : Packet F}
    (q : (a.run (c.stageInput tips roots raw z₀.1 z₀.2)).1 = (b₈,d₁))
    (p : Code F (Packet F) (Hits F)) (b : Code F LastStep Rosters) :
    let z := c.stageInput tips roots raw z₀.1 z₀.2
    let v := p.run d₁
    let r := v.1
    let l := b.run (finishInput w z₀ b₈ r.1.1.1.1.2.1 r.1.1.2.1 r.2,tips)
    (linkPass a p b).run z = ((r,l.1),(a.run z).2+(v.2+l.2)) := by
  dsimp only
  rw [linkPass_run,q]
  exact congrArg (fun j => (((p.run d₁).1,(b.run (j,tips)).1),
    (a.run (c.stageInput tips roots raw z₀.1 z₀.2)).2 + ((p.run d₁).2+(b.run (j,tips)).2)))
    (sending_eq k z₀ b₈ raw tips roots _)

/-! One run updates all group labels, passive rosters and their first active members. -/
set_option maxHeartbeats 1400000 in
theorem sparse_first (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (StartParts F) (Hits F × Rosters)) (read : Peek F)
      (C M K A L : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids} {raw : Mem (Pile F)}
      {z : Layers} {ζ : Pocket F}
      (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
      (v : HeaderReads w raw) (g : Regime w z),
      c.chart = litData (hopBack x).1.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      Denotes x n ζ → Ordered n x → Held.Frame F →
      ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      RosterOutput (h.withDir (in_release h b v g.1 g.2)) y read C M K A L
        (p.run (c.stageInput tips roots raw z.1 z.2)) := by
  obtain ⟨p,r,C,M,K,L,pos,t⟩ := sparse_labels F
  obtain ⟨D₁,a,t₁⟩ := before_program F
  obtain ⟨D₂,u,t₂⟩ := conclude_program F
  let A := 2*D₁+D₂*3
  refine ⟨linkPass a p u,r,C,M+A,K+A,A,L,pos,?_⟩
  intro n U H _ D R x P w c tips roots raw z ζ h b v g k o n₀ m₀ q a₀ g₀ y
  obtain ⟨e,d⟩ := before_spec h b v g.1 g.2 k t₁
  rw [link_pass (z₀:=z) k e p u]
  have h' := h.withDir (in_release h b v g.1 g.2)
  obtain ⟨j,T,t₃,t₄,j₀,m,f,s,e₁,B,V,H₀,E,H₁,H₂,H₃,r₀⟩ := t h' b k o n₀ m₀ y
  obtain ⟨l₁,l₂⟩ := g.1.split c.rule c.outline h.list b v
  obtain ⟨s₁,s₃,s₄,s₂⟩ := s.roster_spec y o h.list b g (b₈:=c.onRelease roots raw z.1)
    l₁ l₂ V B q a₀ g₀ d h.heads t₂
  refine ⟨j,T,t₃,t₄,j₀,m,f,s,e₁,?_,?_,?_,?_,V,H₀,E,H₁,H₂,H₃,r₀⟩
  · dsimp only
    rw [E]
    exact s₂
  · dsimp only
    rw [E]
    exact s₁
  · dsimp only
    rw [E]
    exact s₃
  · dsimp only
    rw [E]
    exact s₄

end NR53.Front.Look.ScanEnv
