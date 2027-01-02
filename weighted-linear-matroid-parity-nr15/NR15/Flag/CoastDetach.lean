import NR15.Flag.GateClear
import NR15.Flag.GateTerms
import NR15.Flag.GateChain

/-! Factor a retiring labeled assignment into a heavy child response
and a side word in the span of words of bounded length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j : J} {x y z : N → F} {b : F}

open NR53.Wedge.Recover NR15.Root.Tags NR15.Tier.Tree.Heavy
variable {D S : Type} [DecidableEq D] [Fintype D] [Fintype S] [Fintype H]
  {Q : H → Tagged F N D} {m : H} {T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ}
  {X Y : Channel F N} {B : Finset D}
  {small : S → C} {large : J → C}

theorem detach
    (sound : Sound Q R stem) (acct : Account Q R pay own) (sub : T ⊆ R)
    (q : Use Q T B w b X Y)
    (e : m ∈ T) (n : markedOn own B m) (h : Y ≠ 0) :
    Nonempty (Leg Q stem m (partID own B m)) := by
  obtain ⟨A,B',_,_,_,U,_,_,_,V,l,n',v',eq',g'⟩ := head sound acct q sub (sub e) n

  have same : partID own B m = A := by
    ext i
    rw [partID,mem_filter,eq',mem_union]
    refine ⟨fun h => h.1.resolve_right ?_,fun k => ⟨Or.inl k,(acct.price _ (sub e) l).1 k⟩⟩
    intro r
    have p := use_priced (S:=T \ {m}) (B:=own) (Z:={a | ∃ t ∈ T \ {m}, a ∈ own t})
      (fun k e => acct.price k (sub e.1))
      (fun _ e _ f => acct.dis (sub e.1) (sub f.1))
      (fun k e _ y => ⟨k,e,y⟩) v'
    obtain ⟨j,b,o⟩ := p.1 r
    exact Set.disjoint_left.mp (acct.dis (sub b.1) (sub e) b.2) o h.2
  rw [same]
  refine ⟨U,⟨_,_,_,l⟩,?_⟩
  intro p
  apply h
  rw [g',p]
  simp [spoke]

end NR15.Flag.Pf.Tag.Setting

