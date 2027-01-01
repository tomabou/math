import FastLDMI.Audit.Queue.Route

/-! # The actual left response determines the second call -/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

variable {K T S : Type} [Field K] {a n : ℕ} {δ : MM.Bank}
    {op : Machine T S a K} {L M : Clock.Queue T a K} {Y Z : Msg a K} {x : S}

theorem plug {A B : Type} {p q : Pulse A} {f g : A → Pulse B}
    (u : p = q) (h : f p.val = g q.val) :
    (p >>= f) = (q >>= g) := by
  apply same <;> simp only [Pulse.bind_val,Pulse.bind_time,h,congrArg Pulse.time u]

/-- The two calls only have to agree at the replies that occur.
The hypothesis does not quantify over any cost or timing estimate. -/
def Agrees (f g : Solver T S a K) (L : Clock.Queue T a K) :=
  ∀ (Y : Msg a K) (x : S), Y.length = (raw L).length → f L Y x = g L Y x

variable {f g : Solver T S a K}

theorem reply_exact (t : δ.Good) (w : Agrees f g M)
    (h : Y.length = (raw M).length) (v : Clock.Result S a K) :
    reply δ M (f M) Y v = Clock.resume δ g M Y v := by
  obtain ⟨u,ℓ⟩ := update_exact t v.2 (one M).val Y (by rw [(one_ok M).1,h])
  unfold reply Clock.resume
  refine plug rfl ?_
  refine plug rfl ?_
  refine plug rfl ?_
  refine plug u ?_
  simp only [Pulse.fst,Pulse.snd]
  rw [← u]
  have b := w (update δ v.2 (one M).val Y).val v.1 (by rw [ℓ,(one_ok M).1])
  refine plug b ?_
  rw [b]

/-- Counts for the two slices, proved without computing the counts. -/
theorem split_valid (L M : Clock.Queue T a K)
    (Y : Msg a K) (e : Y.length = (raw L).length + (raw M).length) :
    let w := cut (one L).val Y
    w = Clock.split (one L).val Y ∧
      w.val.1.length = (raw L).length ∧ w.val.2.length = (raw M).length := by
  rw [(one_ok L).1]
  have u : (raw L).length ≤ Y.length := by omega
  have a := split_ok (raw L) (Y.take (raw L).length) (Y.drop (raw L).length)
    (by simp [List.length_take,Nat.min_eq_left u])
  rw [List.take_append_drop] at a
  dsimp only
  refine ⟨cut_exact _ _ u,?_⟩
  rw [cut_exact _ _ u,a.1]
  simp only [List.length_take,List.length_drop]
  omega

theorem both_exact (t : δ.Good) (l : Agrees f g L) (r : Agrees f g M)
    (e : Y.length = (raw L).length + (raw M).length) :
    both δ L M (f L) (f M) Y x = Clock.partition δ g L M Y x := by
  obtain ⟨u,b,c⟩ := split_valid L M Y e
  unfold both Clock.partition
  refine plug rfl ?_
  refine plug u ?_
  rw [← u]
  refine plug rfl ?_
  refine plug rfl ?_
  have q := l _ x b
  refine plug q ?_
  simp only [Pulse.fst,Pulse.snd]
  rw [q]
  exact reply_exact t r c _

end
end FastLDMI.Audit.Queue
