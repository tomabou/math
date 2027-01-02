import NR15.Tier.OAReady
/-! Lift columns and answer tables without changing physical names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

theorem lift_arm (s : Stars K h) (u : AllOrNone h S) (D : Finset S) :
    arms (here S e) (owner u s.idem) D = arms e h (castOut D) := by
  have t : castOut (Wires.touched (owner u s.idem) D) = Wires.touched h (castOut D) := by
    ext x
    constructor
    · intro v
      obtain ⟨j,a,rfl⟩ := mem_image.mp v
      obtain ⟨m,n⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨(mem_out _).mpr m,fun q => n (Subtype.ext q)⟩
    intro v
    obtain ⟨a,n⟩ := mem_filter.mp v
    obtain ⟨j,u₀,rfl⟩ := mem_image.mp a
    exact (mem_out _).mpr (mem_filter.mpr ⟨u₀,fun q => n (congrArg Subtype.val q)⟩)
  rw [arms,image_cast,t]
  rfl

theorem lift_free (m : LinearIndependent F (emitted w)) :
    LinearIndependent F (emitted (w.map liftNote)) := by
  let a : Fin (w.map liftNote).length → Fin w.length :=
    Fin.cast (List.length_map _)
  let l : (I → F) →ₗ[F] (S → F) := ⟨⟨cut S,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  apply LinearIndependent.of_comp l
  have d : l ∘ emitted (w.map liftNote) = emitted w ∘ a := by
    funext i
    simp [emitted,l,a,liftNote]
    exact cut_extend .. 
  rw [d]
  exact m.comp a (Fin.cast_injective _)

theorem lift_sent (s : Stars K h) (u : AllOrNone h S)
    (p : Wires.Correct (here S e) (here S χ) 0 q w r.1)
    (a : ∀ j (m : j < w.length), Stack.Lists (r.2 j)
        (arms (here S e) (owner u s.idem) w[j].2)) :
    Sent e h χ S (w.map liftNote) r := by
  refine ⟨p.size.trans (List.length_map _).symm,?_,?_,?_,p.indices,?_,?_⟩
  · intro j m
    rw [List.getElem_map]
    exact lift_arm (e:=e) s u _ ▸ a j (by simpa using m)
  · intro j m
    rw [List.getElem_map]
    exact sub_out _
  · intro j m i n
    rw [List.getElem_map] at n
    by_cases t : i ∈ S
    · exact p.color j (by simpa using m) ⟨i,t⟩ (by simpa [liftNote,extend,t] using n)
    exact (n (extend_on _ _ _ t)).elim
  · intro a g b j m z
    rw [List.getElem_map]
    exact (p.full a (cut S g) (fun i _ => b i i.property)
      j (by simpa using m) z).trans (cast_dot ..).symm
  intro a g b j m z
  rw [List.getElem_map]
  exact (p.dark a (cut S g) (fun i t => b i ⟨i.property,t⟩)
    j (by simpa using m) z).trans (cast_dot ..).symm

end NR15.Tier.OA
