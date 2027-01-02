import NR15.Flag.GateMix
import NR15.Tier.Split

/-! Only children carrying an actual retiring label count. Erasing
blank children does not modify the equality word. Exposing a marked
child at the front does not require any ordering assumptions. -/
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

open NR53.Wedge.Recover NR15.Root.Tags
variable {D : Type} [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ}
  {X Y : Channel F N} {B : Finset D}

theorem trim (sound : Sound Q R stem) (acct : Account Q R pay own)
    (q : Use Q S B w b X Y)
    (sub : S ⊆ R)
    (keep : ∀ i ∈ S, ∀ l ∈ B, l ∈ own i → i ∈ T) :
    ∃ u d z, Use Q T B u d z Y := by
  induction q generalizing T with
  | empty => exact ⟨_,_,_,.empty _⟩
  | @take S i w b u d X Y Z U A B h a _ ih =>
    by_cases n : A = ∅
    · subst A
      rw [empty_union,sound.blank _ (sub h) _ ⟨w,b,X,a⟩,one_mul]
      exact ih (Set.sdiff_subset.trans sub)
        fun j e l x => keep _ e.1 _ (mem_union_right _ x)
    obtain ⟨l,g⟩ := nonempty_iff_ne_empty.mpr n
    have m := keep i h l (mem_union_left _ g) ((acct.price _ (sub h) a).1 g)
    obtain ⟨_,_,_,t⟩ := ih (T:=T \ {i}) (Set.sdiff_subset.trans sub)
      (fun j e l x p => ⟨keep _ e.1 _ (mem_union_right _ x) p,e.2⟩)
    exact ⟨_,_,_,.take m a t⟩

theorem moveAcross {x : Channel F N} {i j : N} {z : N → F}
    (f : focus i x = x) (h : vac x = 0) :
    x * spoke F j z = spoke F j z * x := by
  rw [← spoke_eq i f h]
  change gen F _ * gen F _ * (gen F _ * gen F _) = _
  rw [mul_assoc,commute_vec,← mul_assoc,commute_vec,mul_assoc]
  rfl

def markedOn (own : H → Set D) (B : Finset D) (i : H) :=
  ∃ l ∈ B, l ∈ own i

theorem head (sound : Sound Q R stem) (acct : Account Q R pay own)
    (q : Use Q S B w b X Y)
    (sub : S ⊆ R) (t : m ∈ R) (n : markedOn own B m) :
    ∃ A B' u d z y w' b' X' Y', Q m A u d z y ∧ markedOn own A m ∧
      Use Q (S \ {m}) B' w' b' X' Y' ∧ B = A ∪ B' ∧
      Y = spoke F (stem m) (response (coord F (stem m)) y) * Y' := by
  induction q with
  | empty =>
    obtain ⟨_,u,_⟩ := n
    exact (notMem_empty _ u).elim
  | @take S i w b u d X Y Z U A B h a v ih =>
    obtain ⟨l,g,p⟩ := n
    have l_in : ∀ j ∈ B, ∃ t ∈ S \ {i}, j ∈ own t := by
      intro j r
      have m := use_priced (S:=S \ {i}) (B:=own) (Z:={a | ∃ t ∈ S \ {i}, a ∈ own t})
        (fun k e => acct.price k (sub e.1))
        (fun _ e _ f => acct.dis (sub e.1) (sub f.1))
        (fun k e _ y => ⟨k,e,y⟩) v
      exact m.1 r

    by_cases eq : i = m
    · subst i
      have la : l ∈ A := (mem_union.mp g).resolve_right fun r => by
        obtain ⟨j,e,u⟩ := l_in l r
        exact Set.disjoint_left.mp (acct.dis (sub e.1) t e.2) u p
      have nz : A ≠ ∅ := nonempty_iff_ne_empty.mp ⟨l,la⟩
      have w : Value Q m A Y := ⟨_,_,_,a⟩
      exact ⟨_,_,_,_,_,_,_,_,_,_,a,⟨l,la,p⟩,v,rfl,by
        rw [spoke_eq _ (sound.fixed _ t _ _ w) (sound.safe _ t _ nz _ w)]⟩
    have lb : l ∈ B := (mem_union.mp g).resolve_left
      fun r => Set.disjoint_left.mp (acct.dis (sub h) t eq) ((acct.price _ (sub h) a).1 r) p
    obtain ⟨A',B',_,_,_,y,_,_,_,Y',a',n',v',eq',g'⟩ :=
      ih (Set.sdiff_subset.trans sub) ⟨l,lb,p⟩
    rw [show (S \ {i}) \ {m} = (S \ {m}) \ {i} by ext; simp;tauto] at v'
    have w' : Value Q i A Y := ⟨_,_,_,a⟩
    refine ⟨_,_,_,_,_,_,_,_,_,_,a',n',.take ⟨h,eq⟩ a v',?_,?_⟩
    · rw [eq',union_left_comm]
    rw [g',← mul_assoc,← mul_assoc]
    by_cases e : A = ∅
    · subst A
      rw [sound.blank _ (sub h) _ w',one_mul,mul_one]
    rw [moveAcross (sound.fixed _ (sub h) _ _ w') (sound.safe _ (sub h) _ e _ w')]

end NR15.Flag.Pf.Tag.Setting
