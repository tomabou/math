import Rank2.Internal.AuditNetwork

/-! Conversion from the actual path tables to the premises needed
for the two simultaneous descents. The endpoint of a truncated route
determines the boundary edge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Play
open Internal.Cut Expose.Play Expose.Device
open Internal.Bridge (frames)
open scoped Classical

variable {m d n b i : ℕ} {X Y : Set (Fin m)}
    {x y t u r : Fin m} {p : Grow.Parent m}
    {G : Roads m} {T : Span X} {f : Gear d m (frames m)} {P : Claim m}

theorem inner (s : Recorded T x) (ht : t ∈ X)
    (hk : ∀ n ≤ m, Expose.Play.Trail (Graph T.arcs) X t x n → game f G i b P) :
    game f G i (m+b) P := by
  refine Dispatch.pay x (s := Dispatch.path _ x s.parent X t x)
    (S := fun z => z.1 ≤ m ∧ Grow.Path s.parent X t x z.1 z.2.2) ?_ ?_
  · intro K _ _ g a W _
    apply (Dispatch.path_ok g a x s.valid ht ht).change
    rintro ⟨n,v,w⟩ ⟨hn,hp,hv⟩
    change v = x ∨ s.parent v ∉ X ∧ Grow.back s.parent v (s.parent v) at hv
    have he : v = x := hv.resolve_right fun h => h.1 (s.valid.arrow h.2).1
    subst v
    exact ⟨hn,hp⟩
  rintro ⟨n,v,w⟩ ⟨hn,hp⟩
  exact hk n hn ((hp.trail hn).mono (fun _ _ h => T.symm (s.valid.arrow h).2.2))

theorem outer (s : Grow.Forest (Graph G.arcs) {r} Set.univ p) (ht : t ∉ X)
    (hk : ∀ v n, n ≤ m → Expose.Play.Trail (Graph G.arcs) Xᶜ t v n →
      (v = r ∨ p v ∈ X ∧ Graph G.arcs v (p v)) → game f G i b P) :
    game f G i (m+b) P := by
  refine Dispatch.pay r (s := Dispatch.path _ r p Xᶜ t r)
    (S := fun z => z.1 ≤ m ∧ Grow.Path p Xᶜ t z.2.1 z.1 z.2.2 ∧
      (z.2.1 = r ∨ p z.2.1 ∉ Xᶜ ∧ Grow.back p z.2.1 (p z.2.1))) ?_ ?_
  · intro K _ _ g a W _
    exact Dispatch.path_ok (Y := Xᶜ) g a r s (Set.mem_univ _) ht
  rintro ⟨n,v,w⟩ ⟨hn,hp,hv⟩
  exact hk v n hn ((hp.trail hn).mono (fun _ _ h => G.symm (s.arrow h).2.2))
    (hv.imp_right (fun e => ⟨not_not.mp e.1,G.symm (s.arrow e.2).2.2⟩))

end Rank2.Audit.Play
