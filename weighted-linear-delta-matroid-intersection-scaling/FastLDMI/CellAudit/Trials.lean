import FastLDMI.CellAudit.Memory
import FastLDMI.Global.Cache.Contract
import FastLDMI.Global.Marked.High

/-! Boot, watch and response of a controller sharing the selected cache implementation. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI LDMI.Check Global Global.Cache Pulse
noncomputable section

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [Field K] [DecidableEq K] {n : ℕ} {r : Rig T I K n} {G : Cargo T I K}
variable {c : Marked.Controller T I K} {p : Finder.Plate.Process T I K}

/-- Only operations matter. The erased predicates and analytic balances
of the controller do not appear in this relation. -/
structure Linked (r : Rig T I K n) (p : Finder.Plate.Process T I K)
    (c : Marked.Controller T I K) : Prop where
  install : c.side.install = r.install
  next : c.side.next = r.next
  update : c.side.update = r.update
  locate : c.side.locate = r.locate p

variable (h : Linked r p c) (a : I → ℤ) (x : Packet T I K)
include h

theorem Linked.boot (z : Cache.Raw T I K) : Kept r (Marked.boot c z).val.2 := by
  simp only [Marked.boot,Marked.initial,bind_val,test_val,Pulse.join,h.install]
  split
  · exact installed r _ _
  exact absent r

theorem Linked.watch : Kept r (Marked.watchProgram c a x).val.2.2 := by
  simp only [Marked.watchProgram,Marked.installAt,Marked.attach,bind_val,
    Pulse.join,Pulse.snd,h.install]
  exact installed r _ _

theorem Linked.response (s : Kept r x.2.2) (o : Marked.Answer T I) :
    Kept r (Marked.respond c a x o).val.1.2.2 := by
  cases o with
  | none => exact s
  | some y =>
    simp only [Marked.respond,Pulse.cases,Marked.exchange,Marked.attach,bind_val,
      Pulse.join,Pulse.snd,h.next]
    exact s.next _ _ _

theorem Linked.refresh (s : Kept r G) (l : Finset T) (X : Arbor.Store (Axes T I) K) :
    Kept r (c.side.update l X G).val := by
  rw [h.update]
  exact s.update _ _

end
end FastLDMI.CellAudit

/-! Every successful demand uses the cells returned by preparation and incurs its own search time. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI LDMI.Check Global Global.Cache Pulse
noncomputable section

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [Field K] [DecidableEq K] {n : ℕ} {r : Rig T I K n} {G : Cargo T I K}
variable {c : Marked.Controller T I K} {p : Finder.Plate.Process T I K}

def Presented (r : Rig T I K n) (p : Finder.Plate.Process T I K)
    (z : Rig.Request T I K) (o : Marked.Answer T I) (t : ℕ) :=
  Kept r z.2.1 ∧ ∃ v j, (r.prepare z).val = some v ∧ Supplied r.solver (Aux T I n) v.2.2.1 ∧
    p v o j ∧ t = (r.prepare z).time + 1 + (3 + (1 + 1 + j + 1))

theorem presented {z : Rig.Request T I K} {o : Marked.Answer T I} {t : ℕ}
    (s : Kept r z.2.1) (u : r.locate p z o t) : Presented r p z o t := by
  refine ⟨s,?_⟩
  obtain ⟨a,k,l,⟨d,b⟩,⟨m,e,w⟩,g⟩ := u
  cases a with
  | none => exact False.elim e
  | some v =>
    obtain ⟨j,f,i⟩ := e
    refine ⟨v,j,d.symm,?_,f,by rw [g,b,w,i]; rfl⟩
    exact s.prepare z.1 z.2.2 d.symm

def Reached (r : Rig T I K n) (p : Finder.Plate.Process T I K)
    (c : Marked.Controller T I K) (a : I → ℤ) (x : Packet T I K)
    (b : ℕ × ℕ) (y : Packet T I K × ℕ) (t : ℕ) :=
  ∃ o j, Presented r p (Marked.ask x b).val o j ∧ y = (Marked.respond c a x o).val ∧
    t = (Marked.ask x b).time + 1 + j + 1 + (Marked.respond c a x o).time

theorem Linked.attempt (h : Linked r p c) {x : Packet T I K} {a : I → ℤ}
    {b : ℕ × ℕ} {y : Packet T I K × ℕ} {t : ℕ}
    (s : Kept r x.2.2) (u : Marked.attempt c a (x,b) y t) :
    Kept r y.1.2.2 ∧ Reached r p c a x b y t := by
  obtain ⟨o,j,f,d,e⟩ := u
  rw [h.locate] at f
  subst y
  exact ⟨h.response _ _ s o,o,j,presented s f,rfl,e⟩

end
end FastLDMI.CellAudit

/-! The cap-doubling loop reaches only certified table inputs, including all retries. -/

namespace FastLDMI.CellAudit
open LDMI LDMI.Check Global Global.Cache Numeric Numeric.Dynamic
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] {m n : ℕ}
  {r : Rig (Fin m) I K n} {c : Marked.Controller (Fin m) I K}
  {p : Finder.Plate.Process (Fin m) I K} {d : Data (Fin m) I}
  {x y : Packet (Fin m) I K} {a : I → ℤ} {q : Cap} {t : ℕ}

inductive Audited (r : Rig (Fin m) I K n) (p : Finder.Plate.Process (Fin m) I K)
    (c : Marked.Controller (Fin m) I K) (a : I → ℤ) (d : Data (Fin m) I) :
    Packet (Fin m) I K → Cap → Packet (Fin m) I K → ℕ → Prop
  | stop {x q y k} (go : Reached r p c a x (Doubling.header d q).out (y,0) k) :
      Audited r p c a d x q y (Doubling.overhead d q 0 + k)
  | more {x q v g k y l} (go : Reached r p c a x (Doubling.header d q).out (v,g) k)
      (pos : 0 < g) (tail : Audited r p c a d v (Chart.afterCap q g) y l) :
      Audited r p c a d x q y (Doubling.overhead d q g + k + Doubling.advance q g + l)

theorem Linked.loop (h : Linked r p c) (s : Kept r x.2.2)
    (u : Marked.Loop c a d x q y t) :
    Kept r y.2.2 ∧ Audited r p c a d x q y t := by
  induction u with
  | stop go =>
    obtain ⟨z,k⟩ := h.attempt s go
    exact ⟨z,.stop k⟩
  | more go pos _ ih =>
    obtain ⟨z,k⟩ := h.attempt s go
    obtain ⟨f,t⟩ := ih z
    exact ⟨f,.more k pos t⟩

theorem Linked.batch (h : Linked r p c) (s : Kept r x.2.2)
    (u : Marked.batchOp c a d x y t) :
    Kept r y.2.2 ∧ ∃ k, Audited r p c a d x LDMI.Check.start y k ∧ t = 4+k+1 := by
  obtain ⟨k,w,e⟩ := u
  obtain ⟨f,r⟩ := h.loop s w
  exact ⟨f,k,r,e⟩

end
end FastLDMI.CellAudit
