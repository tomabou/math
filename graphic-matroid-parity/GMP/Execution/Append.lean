import GMP.Execution.Initialize

/-!
# Eliminating fills and implicit boundary conventions together

Translate a program into the same scalar language, replacing both
kinds of fill by a loop over append. Insert division and array guards
in the same pass. A single factor of five pays for both changes.
-/

namespace GMP.Execution.Code

open Domain

variable {F X Y : Type}

/-- Forbid both fill instructions, even in an arm that is never used. -/
def noFill {X Y : Type} : Code F X Y → Bool
  | .alloc _ _ _ | .extend _ _ _ => false
  | .input _ p | .output p _ | .frame p | .bind _ p | .loop _ p | .untilFlag _ p => p.noFill
  | .branch _ p q | .invoke _ _ p q | .pipe p q => p.noFill && q.noFill
  | _ => true

def explicit {X Y : Type} : Code F X Y → Code F X Y
  | .observe t => .observe t.protect
  | .input v p => .input v p.explicit
  | .output p v => .output p.explicit v
  | .frame p => .frame p.explicit
  | .branch b p q => .branch b.protect p.explicit q.explicit
  | .bind t p => .bind t.protect p.explicit
  | .invoke d v p q => .invoke d v p.explicit q.explicit
  | .pipe p q => .pipe p.explicit q.explicit
  | .alloc d n v => .output (buildRows d n v) .snd
  | .extend d n v => buildRows d n v
  | .store d a i v => guardStore d a i v
  | .update d a i v => guardUpdate d a i v
  | .loop n p => .loop n p.explicit
  | .untilFlag n p => .untilFlag n p.explicit
  | p => p

theorem explicit_noFill (p : Code F X Y) : p.explicit.noFill = true := by
  induction p with
  | input _ _ h | output _ _ h | frame _ h | bind _ _ h | loop _ _ h | untilFlag _ _ h =>
    exact h
  | branch _ _ _ h k | invoke _ _ _ _ h k | pipe _ _ h k =>
    exact Bool.and_eq_true_iff.mpr ⟨h,k⟩
  | _ => rfl

variable [Field F] [DecidableEq F]

theorem explicit_spec (p : Code F X Y) (x : X) :
    p.explicit.Defined x ∧ (p.explicit.eval x).1 = (p.eval x).1 ∧
      (p.explicit.eval x).2.length ≤ 5 * (p.eval x).2.length := by
  change p.explicit.Defined x ∧ Within (p.eval x) (p.explicit.eval x)
  induction p with
  | value | reserve | sparseWrite | fresh | append | exchange =>
    exact ⟨trivial,Within.refl _⟩
  | alloc d n v =>
    obtain ⟨ok,same⟩ := buildRows_spec d n v x
    exact ⟨ok,Within.map same Prod.snd⟩
  | extend d n v => exact buildRows_spec d n v x
  | observe t => exact t.protect_spec x
  | input v _ ih => exact ih (v.run x)
  | output _ v ih => exact ⟨(ih x).1,Within.map (ih x).2 v.run⟩
  | frame _ ih => exact ⟨(ih x.2).1,Within.map (ih x.2).2 (Prod.mk x.1)⟩
  | branch t _ _ l r =>
    refine ⟨⟨(t.protect_spec x).1,?_⟩,
      Within.choose (t.protect_spec x).2 (l x).2 (r x).2⟩
    split
    · exact (l x).1
    exact (r x).1
  | bind t _ ih =>
    exact ⟨⟨(t.protect_spec x).1,(ih _).1⟩,
      Within.join (t.protect_spec x).2 (fun _ => (ih _).2)⟩
  | invoke _ v _ _ l r =>
    exact ⟨⟨(l (v.run x)).1,(r _).1⟩,
      Within.join (l (v.run x)).2 (fun _ => (r _).2)⟩
  | pipe _ _ l r =>
    exact ⟨⟨(l x).1,(r _).1⟩,Within.join (l x).2 (fun _ => (r _).2)⟩
  | update d a i v => exact guardUpdate_spec d a i v x
  | store d a i v => exact guardStore_spec d a i v x
  | loop n p ih => exact repeat_spec ih (n.run x) 0 x
  | untilFlag n p ih => exact stop_spec ih (n.run x) 0 x

end GMP.Execution.Code
