import NR15.Root.HallRange

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable (r₀ : Raw K h ρ S U R V e)
include r₀

theorem Raw.span (m : j ∈ V) (q : Unseen (domain e j) (weight e j) x)
    (u : ∀ k ∈ V, (e k).area = (e j).area → f ⬝ᵥ incoming e k = 0) : f ⬝ᵥ x = 0 := by
  have z := r₀.valid _ m
  by_cases a : (e j).tier = true
  · obtain ⟨T,l,g,L,p,N,d⟩ := unpack a
    obtain ⟨k,y,L',w,b⟩ := r₀.base _ m _ _ _ _ _ _ d
    have t := r₀.yard.sub (r₀.bounded _ m) z.closed
    rw [d] at t
    have g₀ := r₀.valid k y
    rw [b] at g₀
    rw [domain,weight,d] at q
    refine g₀.1.2.2 f ((complete t g₀.2).mp ?_) x q
    intro v h
    rcases List.mem_append.mp h with p|p
    · obtain ⟨i,r,_,A,B,e'⟩ := r₀.first _ y _ _ _ _ _ _ b _ p
      have z := u i r (by rw [e',d]; rfl)
      rw [incoming,e'] at z
      exact z
    obtain rfl := List.mem_singleton.mp p
    have w := u k y (by rw [b,d]; rfl)
    rw [incoming,b] at w
    exact w

  obtain ⟨T,l,b,d⟩ := Valid_second z a
  have t := u j m rfl
  rw [incoming,d] at t
  change f ⬝ᵥ axis F l = 0 at t
  rw [d] at z
  rw [domain,weight,d] at q
  have w : On {l} x := by
    have g : axis F b ⬝ᵥ x = 0 := q.2
    rw [axis_dot] at g
    intro i n
    by_cases p : i = b
    · rwa [p]
    exact q.1 i (by change i ∉ ({l,b} : Finset I); simpa [p] using n)
  rw [Bay.singleton w,dotProduct_smul,t,smul_zero]

theorem Raw.ends (s : j ∈ V) : End (domain e j) (weight e j) (axis F (out e j)) :=
  (r₀.valid _ s).endAt

theorem Raw.nonempty (s : j ∈ V) : (e j).area.Nonempty := by
  refine ⟨out e j,(r₀.valid _ s).contained ?_⟩
  by_contra n
  have z := (r₀.ends s).on _ n
  simp [axis] at z

end NR15.Root.Hall
