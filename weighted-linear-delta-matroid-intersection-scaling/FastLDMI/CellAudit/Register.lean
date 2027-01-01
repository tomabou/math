import FastLDMI.CellAudit.Origin
import FastLDMI.Global.Cot.Handle
import FastLDMI.Global.Feed.Run
import FastLDMI.Global.Passage.Form
import FastLDMI.Global.Passage.Cover
import FastLDMI.Global.Lineup.Visit

/-! The two register writes and the stages exported for application. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
noncomputable section

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [Field K]
  {σ : Solver K}
variable [Fintype V] [Fintype W] [DecidableEq K] {R : Register V W K}

/-- A stage belongs to the pair of a generated record, in either direction. -/
def Issued (σ : Solver K) (U : Type) [DecidableEq U] (s : Delivery.Stage W K) :=
  ∃ (x : Cell U K) (a b : Delivery.Stage W K),
    Born σ ⟨x,some (a,b)⟩ ∧ (s = a ∨ s = b)

def Listed (σ : Solver K) (U : Type) [DecidableEq U] (l : Delivery.Pack W K) :=
  ∀ s ∈ l, Issued σ U s

omit [DecidableEq K] [Fintype W] [Fintype V] in
theorem Sound.archive (g : Sound σ R) (p : Bool) (v : Axis V)
    (i : V) (q : V → ℤ) (n : ℕ) :
    Sound σ (Cot.archive p v i q n R).val := by
  cases p
  · exact g
  simp only [Cot.archive,test_val,↓reduceIte,bind_val,ref_val,Slate.record_val]
  exact g.change i n (.leaf ..)

theorem Sound.emit (g : Sound σ R) (v : Axis V) (ω : Axis W)
    (p : Slate.Plan V W K) (d : List (W → K)) :
    let z := (Slate.emitAt v ω σ p d R).val
    Issued σ V z.1 ∧ Sound σ z.2 := by
  obtain ⟨u,h,e⟩ := g.load v p.sheet.x.q p.root p.sizes
  have w : Born σ (Slate.save (Clay.accept (fin p.n) v ω (σ p.n) p.sheet d
      (fun i => (u i).cell)).val) := .node v ω p d u h
  simp only [Slate.emitAt,bind_val,ref_val,e,(Slate.insertGift_ok ..).1]
  exact ⟨⟨_,_,_,w,Or.inl rfl⟩,g.change _ _ w⟩

end
end FastLDMI.CellAudit

/-! The right half receives the register returned by the left half. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
noncomputable section

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [Field K]
  {σ : Solver K}
variable [Fintype V] [Fintype W] [DecidableEq K] {R : Register V W K}

variable (v : Axis V) (ω : Axis W) (T : MM.Seed) (M e : ℕ)
  (H : List Delivery.Tag) (Y : Finset W)

theorem Sound.build (g : Sound σ R) (n : ℕ) (p : Feed.Stream (Slate.Plan V W K) W K) :
    let t := (Feed.build T ω M e H Y (Slate.emitter v ω σ) n p R).val
    Listed σ V t.1 ∧ Sound σ t.2 := by
  induction n generalizing p R with
  | zero => exact ⟨fun _ h => False.elim (List.not_mem_nil h),g⟩
  | succ n ih =>
    cases p with
    | nil => exact ⟨fun _ h => False.elim (List.not_mem_nil h),g⟩
    | cons u l =>
      cases l with
      | nil =>
        obtain ⟨a,b⟩ := g.emit v ω u.1 u.2
        refine ⟨?_,b⟩
        intro s h
        have k : s ∈ [(Slate.emitAt v ω σ u.1 u.2 R).val.1] := h
        exact (List.mem_singleton.mp k).symm ▸ a
      | cons z l =>
        let p := u :: z :: l
        let x := (River.cut p p).val
        let d := Feed.build T ω M e H Y (Slate.emitter v ω σ) n
        let a := (d x.1 R).val
        let b := (d (Feed.transfer T ω M e H Y a.1 x.2).val a.2).val
        obtain ⟨m,t⟩ : Listed σ V a.1 ∧ Sound σ a.2 := ih g x.1
        obtain ⟨r,s⟩ : Listed σ V b.1 ∧ Sound σ b.2 := ih t _
        refine ⟨?_,s⟩
        change Listed σ V (River.chain a.1 b.1).val
        rw [River.chain_val]
        exact fun i k => (List.mem_append.mp k).elim (m i) (r i)

end
end FastLDMI.CellAudit

/-! Both emitted packs use stages produced by the same cache solver. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
noncomputable section

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [Field K]
  {σ : Solver K}
variable [Fintype V] [Fintype W] [DecidableEq K] {R : Register V W K}

open Global.Passage

omit [Fintype V] [Fintype W] [DecidableEq K] in
theorem Sound.withdraw (g : Sound σ R) (S : Manual.Script V W K) :
    Listed σ V (Passage.withdraw R S).val := by
  simp only [Passage.withdraw,roll_val,bind_val,ref_val,Slate.find_val]
  induction S with
  | nil => exact fun _ e => False.elim (List.not_mem_nil e)
  | cons b l ih =>
    rw [List.foldr_cons]
    cases h : R b.hub b.n with
    | none => exact ih
    | some a =>
      obtain ⟨cell,_|⟨x,y⟩⟩ := a
      · exact ih
      intro t e
      rcases List.mem_cons.mp e with v|v
      · subst t
        exact ⟨cell,x,y,g _ _ _ h,Or.inr rfl⟩
      exact ih t v

variable (q : Device V W) (b : Manual.Entry V W K) (S : Manual.Script V W K)
  {x : Cot.Physical V W K}

theorem Sound.create (g : Sound σ x.1) : Sound σ (Passage.create q σ b S x).val.1 := by
  let Y := (Passage.marks q.ω q.c.d b.scope).val
  let t := (Passage.dispatch x.2.2 (b::S) []).val
  exact (g.build q.c.v q.ω q.seed q.base q.bits q.tags Y (q.bits+1) t).2

omit [Fintype V] [Fintype W] in
theorem Sound.retire (g : Sound σ x.1) : Sound σ (Passage.retire q b S x).val.1 := g

end
end FastLDMI.CellAudit

/-! Grouped, singleton and empty blocks preserve the register in both traversal directions. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
noncomputable section

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [Field K]
  {σ : Solver K}
variable [Fintype V] [Fintype W] [DecidableEq K] {R : Register V W K}

open Global.Passage

variable (p : Bool) (q : Device V W) (m : V → V) (d : Seek.Mask V)
  {x : Cot.Physical V W K}

theorem Sound.act (h : Sound σ x.1) (b : Manual.Entry V W K) (l : Manual.Script V W K) :
    Sound σ (Lineup.act p q σ m b l x).val.1 := by
  simp only [Lineup.act,bind_val,ref_val]
  cases b.run with
  | none => exact h.archive p q.c.v b.hub b.rates b.n
  | some =>
    cases p
    · exact h.retire q b l
    exact h.create q b l

theorem Sound.piece (h : Sound σ x.1) (B : Manual.Script V W K) :
    Sound σ (Lineup.piece p q σ m d B x).val.1 := by
  rw [Lineup.piece,bind_val]
  cases (Lineup.trim d B).val with
  | nil => exact h
  | cons b l => exact h.act p q m b l

theorem Sound.visit (h : Sound σ x.1) (l : List (Manual.Script V W K)) :
    Sound σ (Lineup.visit p q σ m d l x).val.1 := by
  induction l generalizing x with
  | nil => exact h
  | cons b l ih =>
    cases p
    · exact ih (h.piece false q m d b)
    exact (ih h).piece true q m d b

theorem Sound.run (h : Sound σ x.1) (B : Manual.Script V W K) :
    Sound σ (Lineup.run p q σ m d B x).val.1 :=
  h.visit p q m d _

end
end FastLDMI.CellAudit
