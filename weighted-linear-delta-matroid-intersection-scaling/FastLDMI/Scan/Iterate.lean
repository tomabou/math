import FastLDMI.Scan.Select

/-!
# A bounded implementation of the scan driver

The three outer passes each have as many slots as the input axis.
Once stopped the state stays unchanged.
-/
open LDMI
namespace FastLDMI.Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s : State V K} {i : V} {a : Option V}

namespace State
def advance (s : State V K) (D : Data V K) (d : Axis V) : State V K :=
  match choose d s.starts with
  | some j => s.wake D j
  | none =>
    match choose d (s.waits D) with
    | some j =>
      match s.collision D j d with
      | none => s.commit D j
      | some a => s.resolve j a
    | none => s

theorem advances (s : State V K) (D : Data V K) (d : Axis V) :
    (s.Next D (some (s.advance D d))) ∨ (s.Finished D ∧ s.advance D d = s) := by
  have p := chosen d s.starts
  have q := chosen d (s.waits D)
  unfold advance
  cases e : choose d s.starts with
  | some j => rw [e] at p; exact .inl (.wake j p)
  | none =>
    rw [e] at p
    cases f : choose d (s.waits D) with
    | none => rw [f] at q; exact .inr ⟨⟨p,q⟩,rfl⟩
    | some j =>
      rw [f] at q
      have g := s.earliest_found D j d
      dsimp only
      cases b : s.collision D j d with
      | none => rw [b] at g; exact .inl (.commit j q g)
      | some a => rw [b] at g; exact .inl (.resolve j a q g)

def steps (s : State V K) (D : Data V K) (d : Axis V) (l : List V) :=
  l.foldl (fun x _ => x.advance D d) s

theorem Valid.close (h : s.Valid M) (d : Axis V) (l : List V) (limit : s.fuel ≤ l.length) :
    (s.steps D d l).Closed M := by
  induction l generalizing s with
  | nil =>
    rcases s.advances D d with g|⟨q,_⟩
    · have f := (h.advance g).2
      simp at limit; omega
    · exact ⟨h,q⟩
  | cons v l ih =>
    rw [List.length_cons] at limit
    have t : (s.advance D d).Valid M ∧
        ((s.advance D d).fuel ≤ l.length ∨ (s.advance D d).Finished D) := by
      rcases s.advances D d with g|⟨q,e⟩
      · obtain ⟨p,u⟩ := h.advance g
        exact ⟨p,Or.inl (by omega)⟩
      · rw [e]; exact ⟨h,Or.inr q⟩
    change ((s.advance D d).steps D d l).Closed M
    rcases t with ⟨p,u|q⟩
    · exact ih p u
    · have e : (s.advance D d).steps D d l = s.advance D d := by
        generalize s.advance D d = y at *
        have step : y.advance D d = y := by
          rcases y.advances D d with g|⟨_,f⟩
          · generalize y.advance D d = z at g
            cases g with
            | wake j v => exact (q.1 j v).elim
            | commit j v _ => exact (q.2 j v).elim
            | resolve j _ v _ => exact (q.2 j v).elim
          · exact f
        clear ih limit
        induction l with
        | nil => rfl
        | cons a l k => unfold steps at *; rw [List.foldl_cons,step,k]
      rw [e]; exact ⟨p,q⟩
end State

def output (d : Axis V) (D : Data V K) :=
  (initial D).steps D d (d.indices ++ d.indices ++ d.indices)

theorem complete (m : M.Facts) (d : Axis V) : (output d D).Closed M := by
  apply (initial_valid m).close
  rw [List.length_append,List.length_append,← Axis.len,d.length_eq]
  have := (initial D).fuel_le
  omega

end
end FastLDMI.Scan
