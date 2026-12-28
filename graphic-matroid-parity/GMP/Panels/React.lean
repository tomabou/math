import GMP.Panels.ProbeSpec

/-!
# Applying a comparison signal

An orientation chosen by the numerical routine is used for the
corresponding update. A downward move reports a new pair. Every
other move edits the registry and the numerical directory together.
-/

namespace GMP.Panels.Dispatch

open GMP.Cost Colors UMP.Root

variable {S : Type} {n : ℕ}

abbrev Action := Bool × ℕ × ℕ
abbrev Verdict (S : Type) := Desk S × Action
abbrev Call (S : Type) := Desk S × Keys × Signal

def rejected (s : Desk S) : Run (Verdict S) := ret (s,false,0,0)

def react (q : Directory S) (p : Call S) : Run (Verdict S) :=
  let k := p.2.1
  let tag := p.2.2.1
  branch (Cost.eq tag 4) (fun _ => ret (p.1,true,p.2.2.2)) fun _ =>
  branch (Cost.eq tag 0)
    (fun _ => Cost.bind (discard q (p.1,k.1,k.2.1)) rejected) fun _ =>
  branch (Cost.eq tag 1)
    (fun _ => Cost.bind (discard q (p.1,k.1,k.2.2)) rejected)
    (fun _ => Cost.bind (unite q (p.1,k)) rejected)

def attempt (D : Service S) (p : Desk S × Keys) : Run (Verdict S) :=
  Cost.bind (sub p.2.1 1) fun d =>
  Cost.bind (frame (probe D) ((p.2.1,p.1.2),p.1.1,d,p.2.2)) fun t =>
  react D.directory ((t.2.2.1,t.1.2),(t.1.1,t.2.1),t.2.2.2)

theorem react_checked (q : Directory S) : Checked Bit (react q) := by
  certify_cost [discard_checked q,unite_checked q]

theorem attempt_checked (D : Service S) : Checked Bit (attempt D) := by
  certify_cost [Checked.frame (W := ℕ × Store) (probe_checked D),react_checked D.directory]

variable {q : Directory S} {C : Catalog q n} {B : Board (Fin n)}
  {u v : Front (Fin n)} {i j a b : Fin n} {sig : Signal} {z : Action}

inductive Outcome (B : Board (Fin n)) (u : Front (Fin n)) (i j : Fin n) :
    Front (Fin n) → Action → Prop where
  | stuck {v : Front (Fin n)} (bad : B.Failed u v i j) : Outcome B u i j v (false,0,0)
  | descend {a b : Fin n} (req : u.Request a b) (cross : Cross (B.A i) (B.A j) a b) :
      Outcome B u i j u (true,a.val,b.val)

theorem Outcome.reverse (h : Outcome B u i j v z) (levels : B.level i = B.level j) :
    Outcome B u j i v z := by
  cases h with
  | stuck bad => exact .stuck (bad.reverse levels)
  | descend req g => exact .descend req (Cross.swap_columns g)

variable {s : Desk S} {t : Run (Verdict S)} {k price : ℕ}

def Settled (B : Board (Fin n)) (C : Catalog q n) (u : Front (Fin n)) (i j : Fin n)
    (base : Desk S) (t : Run (Verdict S)) (price : ℕ) : Prop :=
  ∃ v, Fits C v t.1.1 ∧ Outcome B u i j v t.1.2 ∧
    t.2 + potential C v t.1.1 ≤ potential C u base + price

theorem Settled.reverse (h : Settled B C u i j s t price) (levels : B.level i = B.level j) :
    Settled B C u j i s t price := by
  obtain ⟨v,fit,verdict,cost⟩ := h
  exact ⟨v,fit,verdict.reverse levels,cost⟩

theorem react_down (fit : Fits C u s)
    (req : u.Request a b) (cross : Cross (B.A i) (B.A j) a b) :
    Settled B C u i j s (react q (s,(k,i.val,j.val),4,a.val,b.val)) (C.price + 29) := by
  refine ⟨u,fit,.descend req cross,?_⟩
  change 2 + potential C u s ≤ _
  omega

theorem react_left (fit : Fits C u s) (req : u.Request i j)
    (bad : B.Failed u (u.erase i) i j) (tag : sig.1 = 0) :
    Settled B C u i j s (react q (s,(C.level i,i.val,j.val),sig)) (C.price + 29) := by
  obtain ⟨ok,cost⟩ := fit.discard req.1
  simp only [react,branch,Cost.eq,tag,show decide (0 = 4) = false by rfl,
    Bool.false_eq_true,ite_false,decide_true,ite_true,bind_val,bind_cost,rejected,ret]
  exact ⟨_,ok,.stuck bad,by dsimp only; omega⟩

theorem react_right (fit : Fits C u s) (req : u.Request i j)
    (bad : B.Failed u (u.erase j) i j) (tag : sig.1 = 1) (loc : C.level i = C.level j) :
    Settled B C u i j s (react q (s,(C.level i,i.val,j.val),sig)) (C.price + 29) := by
  obtain ⟨ok,cost⟩ := fit.discard req.2.1
  simp [react,branch,Cost.eq,tag,loc,rejected,ret]
  exact ⟨_,ok,.stuck bad,by dsimp only; omega⟩

theorem react_unite (fit : Fits C u s) (req : u.Request i j)
    (bad : B.Failed u (u.balance i j) i j) (tag : sig.1 = 2 ∨ sig.1 = 3)
    (loc : C.level i = C.level j) :
    Settled B C u i j s (react q (s,(C.level i,i.val,j.val),sig)) (C.price + 29) := by
  obtain ⟨ok,cost⟩ := fit.unite req loc
  rcases tag with t|t <;> simp [react,branch,Cost.eq,t,rejected,ret] <;>
    exact ⟨_,ok,.stuck bad,by dsimp only; omega⟩

theorem react_spec {e : Event (Fin n)} (fit : Fits C u s) (acc : B.Accurate u)
    (eq : C.level = B.level) (reach : B.Reach i j ∨ B.Reach j i)
    (req : u.Request i j) (pos : 0 < B.level i) (law : Answered B.A u u i j e)
    (code : Indicates Fin.val e sig) :
    Settled B C u i j s (react q (s,(C.level i,i.val,j.val),sig)) (C.price + 29) := by
  have same := reach.elim Board.Reach.level (fun h => h.level.symm)
  have loc : C.level i = C.level j := by rwa [eq]
  cases e with
  | eraseLeft =>
    have h := law.resolve_right (by rintro ⟨_,bad,_⟩; contradiction)
    exact react_left fit req (acc.delete req pos h) code
  | eraseRight =>
    have h := law.resolve_right (by rintro ⟨_,bad,_⟩; contradiction)
    have fail := acc.delete req.reverse (same ▸ pos) h
    exact react_right fit req (fail.reverse same.symm) code loc
  | equal =>
    have h := law.resolve_right (by rintro ⟨_,bad,_⟩; contradiction)
    obtain ⟨a,b,t⟩ := h
    have cert := acc.cert.join_equal req.1 req.2.1 a b t
    exact react_unite fit req (acc.merge req pos reach cert) (.inl code) loc
  | mono D =>
    apply react_unite fit req (acc.merge req pos reach ?_) (.inr code) loc
    rcases law with h|⟨_,_,one,hj,a,b⟩
    · obtain ⟨a,b,t,v⟩ := h
      exact acc.cert.join_support req.1 req.2.1 a b t v
    · exact acc.cert.isolated req one hj a b
  | down a b =>
    obtain ⟨low,cross⟩ := law.descend
    change sig = (4,a.val,b.val) at code
    subst sig
    exact react_down fit low cross

end GMP.Panels.Dispatch
