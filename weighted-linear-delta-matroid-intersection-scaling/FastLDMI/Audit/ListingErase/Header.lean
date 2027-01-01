import FastLDMI.Audit.ListingErase.Select
import FastLDMI.Execution.Listing.Equivalence

/-! # Every upper cache invocation starts with the actual control computation

The dependent continuation can only see the control returned by that
invocation. The stamp and the store that hands it to the continuation
are both included in the same transcript. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.ListingErase
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic Subcalls ChoiceErase
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false

variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

open Concrete Spiral Tier.Emit
variable [Field K] [DecidableEq K] {data : Label m i} {b : ℕ}

open Listing

def header (s : Slot) (b N m i M : ℕ) :=
  ∀ x y l, s.body.run x y l → ∃ r,
    s.transcript l = .expr (stamp b N m i M) :: .unit .store :: r ∧
    elapsed (s.transcript l) = (preset b N m i M >>= unpack).time + 3 + elapsed r

theorem bind_header {M : ℕ} {f : Controls b N m i M → Task A B}
    (g : ∀ u, Translation (f u)) :
    header (entry (Translation.bind (stamp b N m i M) g)) b N m i M := by
  intro x y l e
  let p := stamp b N m i M
  let body := Listing.compile (g p.val).code
  change (Listing.bind p body).run x y l at e
  obtain ⟨u,_,rfl⟩ := e
  refine ⟨project body.act u,?_,?_⟩
  · exact prepend_eq p body.act u
  change elapsed (project (Listing.dispatch p body.act) (prepend u)) = _
  rw [prepend_eq,Subcalls.append,Subcalls.append,count_eval,count_units]
  change (preset b N m i M >>= unpack).time + 1 + 1 + 1 + _ = _
  rfl

theorem pass {p : A → Prop} (z : Pulse A) (w : p z.val) :
    let c := Pulse.verified z w (fun x e => Pulse.ref (⟨x,e⟩ : Subtype p))
    c.val.val = z.val ∧ c.time = z.time+1+1 := ⟨rfl,rfl⟩

/-- The data fields assigned at setup come from a paid scalar
program. The predicate on the returned subtype is not a test. -/
theorem stamp_pay (b N m i M : ℕ) :
    let p := preset b N m i M >>= unpack
    let c := stamp b N m i M
    c.val.val = p.val ∧ c.time = p.time+1+1 := by
  unfold stamp
  apply pass

def supplied {p : Rack T (Fin i) K} (a : Upper p) (m : ℕ) : Prop :=
  ∃ b N M, header (entry a.rebuild) b N m i M ∧
    (∀ w, header (entry (a.watch w)) b N m i M) ∧
    (∀ w, header (entry (a.batch w)) b N m i M)

theorem pass_header {M : ℕ} (D : Controls b N m i M → Rack T (Fin i) K)
    (k : ∀ x, Upper (D x)) :
    supplied (Upper.staged (stamp b N m i M) D k) m := by
  refine ⟨b,N,M,?_,?_,?_⟩
  · exact bind_header (f:=fun x => (D x).rebuild) (fun x => (k x).rebuild)
  · intro w
    exact bind_header (f:=fun x => (D x).watch w) (fun x => (k x).watch w)
  · intro w
    exact bind_header (f:=fun x => (D x).batch w) (fun x => (k x).batch w)

def started {p : Bank m i K} (a : Book p) : Prop :=
  ∃ b N M, header (atLabel a .rebuild) b N m i M ∧
    (∀ w, header (atLabel a (.watch w)) b N m i M) ∧
    (∀ w, header (atLabel a (.batch w)) b N m i M)

theorem supplied_at {p : Bank m i K} (a : Book p) (h : supplied a.upper m) :
    started a := h

variable {g : Hardware} (v : g.Valid)

theorem launch (P : Program) (h : Geometry m i N u data)
    (s : Margin.Settings) (r : Finder.Tied.Source K) : started (mount v P h s r) := by
  apply supplied_at
  exact pass_header (directDispatch (B:=g.threshold) g v h r)
      (accountFree (b:=g.threshold) g v h r)

theorem move_start {p q : Bank m i K} (eq : p = q) {e : Book p = Book q}
    {b : Book q} (h : started b) : started (e.mpr b) := by
  subst q
  exact h

theorem install_start (P : Program) (h : Geometry m i N u data) (s : Margin.Settings) :
    started (install (K:=K) v P h s) := by
  unfold install
  refine move_start ?_ (move_start ?_ (launch v P h s _))
  · rw [directBuild]
  · rw [Nat.strongRecOn_eq]

theorem chosen_start (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    started (chosen v K n x y) :=
  install_start v (directProgram g v) (Global.shape _ (prepareDims_chosen v.positive n x y))
    (prepareDims g.degree n x y).out

theorem started_all (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    started (clockBook a K n x y) :=
  chosen_start a.property K n x y

theorem installed_header (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    started (Subcalls.tables a K n x y) := by
  have h := started_all a K n x y
  rw [clockBook_eq] at h
  exact h

end
end FastLDMI.Audit.ListingErase
