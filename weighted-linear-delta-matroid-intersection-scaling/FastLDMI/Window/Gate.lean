import FastLDMI.Window.Trial

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

def probe (x : Store V K) (t : Finset V) (z : Trace (H V)) (h : V) :=
  let E := display x t
  let D := display (release x) t
  let R := z.roster E (drift x) (fun _ => ∅)
  duplicate D.hub D.B (R.read (inl h)) (R.border D (z.via (inl h)))

theorem Arrival.trial (w : Arrival x t)
    (m : x.m h = h) (b : below x h = some (y,f)) (r : z.Ordered (display x t))
    (a : z.on (inl h)) :
    ∃ d, (∀ i ∈ d, (display x t).hub i = inl h) ∧ Complete (probe x t z h) d := by
  let C := fun i => x.m i = h
  let e : Subtype C → V := Subtype.val
  let k : Subtype C := ⟨h,m⟩
  let l : Subtype C → H V := fun i => inl i.val
  let D := display (release x) t
  let R := z.roster (display x t) (drift x) (fun _ => ∅)
  let g := R.border D (z.via (inl h))
  obtain ⟨n,i,j,o⟩ := w.parent (T := fun _ => ∅) m b r a
  obtain ⟨_,_,_,_,_,p⟩ := w.expires h y f m b
  have s : Span C e := Span.subtype _
  obtain ⟨A,v⟩ := p.low.heads s
  have v₀ : g ∘ l ≠ 0 := fun x => o (congrFun x ⟨i,j⟩)
  obtain ⟨d,u⟩ := DTree.branch_force (k := k) p s rfl v (g ∘ l) v₀ n
  refine ⟨d.image l,?_,?_⟩
  · intro a k
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    exact (w.hub_left m b).mpr ⟨j.val,j.property,rfl⟩
  refine pass_embed l (Sum.inl_injective.comp Subtype.val_injective) ?_ ?_ ?_ (fun _ => rfl) u
  · intro j
    change D.hub (inl j.val) = inl (e (Port.hub A j))
    rw [Surface.fullHead v]
    exact w.local_head m b j.property
  · intro i j; exact (w.local_matrix m b i.property j.property).symm
  intro i
  exact (w.reads m b i.property a).symm

end
end FastLDMI.Gliding
