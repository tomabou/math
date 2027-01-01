import FastLDMI.Window.Stage

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

namespace Roster
variable {R : Roster V K} {n : ℕ}
  (p : R.Ready D)

variable {m k₀ : ℕ} {c : V → ℕ} {r : V → V} {a b : Option V}

namespace Ready
include p

omit [DecidableEq V] in
theorem rank_unique (v : 0 < R.rank a) (x : 0 < R.rank b) (q : R.rank a = R.rank b) :
    a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some i => exact ((p.real i x).ne q).elim
  | some i =>
    cases b with
    | none => exact ((p.real i v).ne' q).elim
    | some j => exact congrArg some (p.key _ _ v q)

omit [DecidableEq V] in
theorem rise (z : R.Stage s n c r) (w : k₀ ≤ n) (cut : Cut s c k₀ m) :
    Rise R.rank s.rank k₀ m (rep r) (R.image s) := by
  have a (x : Option V) (v : Present R.rank k₀ x) : Present R.rank n x :=
    ⟨v.1,v.2.trans w⟩
  have b (x : Option V) (v : Present R.rank k₀ x) : Present s.rank m (rep r x) := by
    obtain ⟨l,e,_⟩ := z.rep_spec (a x v)
    exact ⟨l,(cut _ l).mpr (e ▸ v.2)⟩
  refine ⟨b,?_,?_,?_,?_⟩
  · intro x y u v l
    rcases l.eq_or_lt with g|g
    · rw [p.rank_unique u.1 v.1 g]
    obtain ⟨i,h,_⟩ := z.rep_spec (a x u)
    obtain ⟨j,k,_⟩ := z.rep_spec (a y v)
    exact (z.strict i j (by rw [h,k]; exact g)).le
  · intro x u
    exact ⟨⟨b x u,(z.rep_spec (a x u)).2.2⟩,
      fun _ t => z.rep_min (a x u) t.1.1 t.2⟩
  · intro y v x t
    obtain ⟨j,l⟩ := z.bucket_min v.1 t
    have u : Present R.rank k₀ x := ⟨j,l.trans ((cut _ v.1).mp v.2)⟩
    exact ⟨u,z.rep_min (a _ u) v.1 t⟩
  · intro x u y t
    obtain ⟨i,h,_⟩ := z.rep_spec (a x u)
    obtain ⟨j,l⟩ := z.bucket_min i t
    rw [h] at l
    exact l.eq_or_lt.imp_left (p.rank_unique j u.1)

end Ready

theorem Stage.total (z : R.Stage s n c r) (h : s.Valid M) :
    Cut s c n s.last :=
  fun t w => iff_of_true (h.book.bound t) (z.capacity _ w)

end Roster

end
end FastLDMI.Gliding
