import FastLDMI.Execution.Carry

/-!
# Passing the returned extent to a continuation

The loop writes consecutive addresses starting at zero. A continuation
receives the final cursor and an array indexed by that cursor, even if
the list came from an earlier data-dependent computation. The equality
to the mathematical length is a proof, never a guard.
-/

namespace FastLDMI.Pulse.Consecutive

variable {A B C : Type}

/-- A handle with a stored extent. The length of the source list is
only a specification index. -/
structure Filled (A : Type) (n : ℕ) where
  size : ℕ
  agrees : size = n
  view : Fin size → A

noncomputable def finish {n : ℕ} (r : Sheet A) (e : r.next = n)
    (h : ∀ i : Fin n, (r.cell i.val).isSome) : Filled A n :=
  ⟨r.next,e,fun i => (r.cell i.val).get (h (i.cast e))⟩

theorem finish_eq {n : ℕ} (r : Sheet A) (e : r.next = n)
    (h : ∀ i : Fin n, (r.cell i.val).isSome)
    (v : Fin n → A) (w : ∀ i, r.cell i.val = some (v i)) :
    finish r e h = ⟨n,rfl,v⟩ := by
  subst n
  unfold finish
  congr 1
  exact funext fun i => Option.get_of_eq_some _ (w i)

noncomputable def copy (l : List A) : MM.Result (Filled A l.length) :=
  let a := write l 0 (fun _ => none)
  have p := exact l (fun _ => none)
  ⟨finish a.value p.2.1 (fun i => Option.isSome_of_eq_some (p.2.2 i)),a.cost⟩

theorem copy_eq (l : List A) :
    copy l = ⟨⟨l.length,rfl,(vector l).val⟩,(vector l).time⟩ := by
  have p := exact l (fun _ => none)
  unfold copy
  rw [MM.Result.mk.injEq]
  exact ⟨finish_eq _ _ _ _ p.2.2,p.1⟩

def observe (p : Pulse A) : MM.Result A := ⟨p.val,p.time⟩

/-- One sequencing instruction, just as for Pulse.link. -/
def follow (p : MM.Result A) (f : A → MM.Result B) : MM.Result B :=
  let q := f p.value
  ⟨q.value,p.cost+1+q.cost⟩

theorem follow_eq (p : Pulse A) (f : A → Pulse B) :
    follow (observe p) (fun a => observe (f a)) = observe (p >>= f) := rfl

noncomputable def resume (l : List A) (k : Filled A l.length → MM.Result B) :=
  follow (copy l) k

theorem resume_eq (l : List A) (k : Filled A l.length → MM.Result B) :
    resume l k =
      let y := k ⟨l.length,rfl,(vector l).val⟩
      ⟨y.value,(vector l).time+1+y.cost⟩ := by
  unfold resume
  rw [copy_eq]
  rfl

theorem associate (r : Pulse A) (p : A → Pulse B) (q : B → Pulse C) :
    observe ((r >>= p) >>= q) = observe (r >>= fun i => p i >>= q) := by
  simp only [observe,bind_val,bind_time,Nat.add_assoc]

end FastLDMI.Pulse.Consecutive
