import FastLDMI.Audit.SheetLease.Frame

/-! # Disjointness and uniqueness under the actual command contexts -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Tier
open PrivateBatch (paid)
noncomputable section
set_option maxHeartbeats 46000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 2600

open Subcalls
variable {m i : ℕ} {K A : Type} [Field K] [DecidableEq K]

structure Complete (s : A → Requests m i K → Tape → Prop) : Prop where
  placed : ∀ ⦃x j l⦄, s x j l → PrivateBatch.Layout Job.block j l
  single : ∀ ⦃x y j e l r⦄, s x j l → s y e r → x = y ∧ j = e ∧ l = r

theorem Complete.frame {s : Mem m i K → Requests m i K → Tape → Prop}
    (h : Complete s) (r : Global.Raw.Page m i K) : Complete (Frame s r) where
  placed := by
    rintro _ _ _ ⟨x,f,d,_,rfl⟩
    exact (((h.placed d).prepend _).finish _).finish _
  single := by
    rintro _ _ _ _ _ _ ⟨_,_,d,rfl,rfl⟩ ⟨_,_,t,rfl,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := h.single d t
    exact ⟨rfl,rfl,rfl⟩

def Local (g : Probe m i K A) (x : A) (j : Requests m i K) (l : Tape) :=
  x = g.val ∧ j = g.calls ∧ l = g.tape

variable {g : Probe m i K A} {a : Pulse A}

theorem evaluated (v : Verified g a) : Captures (Global.Action.calcOn a) (Local g) := by
  intro x k
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,⟨v.1.1.symm,rfl,rfl⟩,exact_time v.1⟩
  · rintro ⟨_,_,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨v.1.1,exact_time v.1⟩

theorem unique_local (v : Verified g a) : Complete (Local g) where
  placed := by
    rintro _ _ _ ⟨_,rfl,rfl⟩
    exact v.2
  single := by
    rintro _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

def Called (r : Global.Raw.Page m i K) (L : ℕ)
    (s : A → Requests m i K → Tape → Prop) (x : A) (j : Requests m i K) (l : Tape) :=
  ∃ f, s x j f ∧ l = invoke r L f

theorem Complete.called {s : A → Requests m i K → Tape → Prop} (h : Complete s)
    (r : Global.Raw.Page m i K) (L : ℕ) : Complete (Called r L s) where
  placed := by
    rintro _ _ _ ⟨f,d,rfl⟩
    exact ((h.placed d).prepend _).finish _
  single := by
    rintro _ _ _ _ _ _ ⟨_,d,rfl⟩ ⟨_,t,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := h.single d t
    exact ⟨rfl,rfl,rfl⟩

theorem invoked {r : Global.Raw.Page m i K} {L : ℕ}
    {op : Scaling.Task (Mem m i K × ℕ) A}
    {s : A → Requests m i K → Tape → Prop} (h : Captures (op (r.mem,L)) s) :
    Captures (Global.Action.invoke op (Pulse.join r.mem L)) (Called r L s) := by
  intro x k
  constructor
  · rintro ⟨t,p,rfl⟩
    obtain ⟨_,_,u,rfl⟩ := (h (x:=x) (k:=t)).mp p
    exact ⟨_,_,⟨_,u,rfl⟩,invoke_cost _ _ _⟩
  · rintro ⟨_,_,⟨l,u,rfl⟩,rfl⟩
    exact ⟨_,(h (x:=x) (k:=elapsed l)).mpr ⟨_,_,u,rfl⟩,invoke_cost _ _ _⟩


end
end FastLDMI.Audit.SheetLease
