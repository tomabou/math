import FastLDMI.Window.Realign

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {a b : Option V} {m n : ℕ} {f : V → K} {c : K}
  {d : V → ℕ} {P : Finset V} {r : ℕ → ℕ} {q : Option V → ℕ}


variable {E : Data V K} {z : V → Option V}

def Election (s : State V K) (E : Data V K) (q : Option V → ℕ) (r : ℕ → ℕ)
    (d : V → ℕ) (z : V → Option V) :=
  ∀ i, s.active i → ∃ v,
    Best d q (Extras s q (r (s.born i)) (Trace.row E) {s.tag i}) v ∧
    preferred d (r ∘ s.rank) q (some (s.tag i,s.parent i)) v = some (s.tag i,z (s.tag i))

theorem judge (h : s.Closed M) (w : Reorder s r q) (p : Function.Injective d)
    (g : Election s E q r d z) (t : s.active i)
    (u : applicable s D E q (r (s.born i)) {s.tag i}) :
    Lead q (r (s.born i)) (Trace.row E (s.tag i)) (z (s.tag i)) := by
  obtain ⟨v,a,b⟩ := g i t
  have l : Lead s.rank (s.born i) (oldTests s D (s.tag i)) (s.parent i) :=
    ⟨⟨⟨h.valid.prev t,le_rfl⟩,h.valid.label_touch t⟩,
      fun _ z => h.valid.book.early z.1.1 z.2⟩
  have m : Gold s.rank (s.born i) (oldTests s D) {s.tag i} d
      (some (s.tag i,s.parent i)) :=
    .hit (mem_singleton_self _) l (fun j y _ _ => by rw [mem_singleton.mp y])
  have k := compatible h w p u m a
  rw [b] at k
  cases k with
  | hit _ e _ => exact e

theorem elect {v : Option (V × Option V)}
    (u : Best d q (Extras s q (r (s.born i)) (Trace.row E) {s.tag i}) v) :
    ∃ j, preferred d (r ∘ s.rank) q (some (s.tag i,s.parent i)) v = some (s.tag i,j) := by
  cases v with
  | none => exact ⟨_,rfl⟩
  | some a =>
    have m := mem_singleton.mp u.1.1.1
    obtain ⟨a,b⟩ := a
    change a = _ at m
    subst a
    rw [preferred]; split <;> exact ⟨_,rfl⟩

end
end FastLDMI.Gliding
