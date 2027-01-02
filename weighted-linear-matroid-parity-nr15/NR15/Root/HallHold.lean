import NR15.Root.HallFree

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

variable {E J D H : Finset ℕ} (w : Ok K h ρ S U R V e t P)
include w

theorem Ok.hold_first (s : j ∈ V) (d : Free e P j) (a : (e j).tier = true)
    (g : Flush K (mass e t P) B Z) (n : (e j).area ⊆ Z)
    (p : ∀ Y, Live h (e j).area Y → ¬ Nonsingular B Y)
    (u : On (e j).area x) (v : On (e j).area y) :
    Hollow.link B x y = Hollow.link K x y := by
  obtain ⟨v₀,r⟩ := w.move w.best
  have z := w.valid _ s
  have t := w.yard.sub (w.bounded _ s) z.closed
  have b : Filled K h (e j).area (weight e j) := by
    obtain ⟨T,l,f,L,u,N,k⟩ := unpack a
    rw [k] at z
    rw [weight,k]
    exact z.1.2.2
  have y₀ : (e j).area = domain e j := by
    obtain ⟨T,l,f,L,u,N,k⟩ := unpack a
    rw [domain,k]; rfl
  refine (w.screen r g).kept n (p:=axis F (out e j)) (by rw [y₀]; exact w.ends (w.sub s)) ?_ b
    (fun _ h₀ => ⟨t.flat h₀,p _ h₀⟩) u v
  intro y r
  rw [y₀] at r
  exact w.program.clear w.selection (w.free_quiet s d r)

theorem Ok.interior (s : j ∈ V) (d : Free e P j) (r : i ∈ R)
    (eq : (e i).area = (e j).area) (g : Flush K (mass e t P) B Z) (n : (e j).area ⊆ Z)
    (p : Yard B h (e j).area) :
    Hollow.link B (axis F (out e i)) (incoming e j) =
    Hollow.link K (axis F (out e i)) (incoming e j) := by
  have y : out e i ∈ (e j).area := eq ▸ w.atPin r
  by_cases a : (e j).tier = true
  · exact w.hold_first s d a g n p.fresh (on_axis y) ((w.sees s).1.mono (w.contains (w.sub s)))
  have z := w.valid _ s
  obtain ⟨T,l,m,b⟩ := Valid_second z a
  have v := p.pin y
  rw [b] at z y
  rw [(z.1.2 _).mp y] at v
  rw [Hollow.link,Hollow.link,axis_dot,axis_dot,incoming,b,input,
    mulVec,dot_axis,mulVec,dot_axis,w.hit_second s b r eq,g.post.entry,v,neg_zero]

end NR15.Root.Hall
