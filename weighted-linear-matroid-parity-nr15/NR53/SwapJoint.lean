import NR53.SwapRule
import NR53.SwapBlend

/-! Parallel use of the local leading maps on disjoint components requires only equality of the recorded prices on each component. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

section
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}

structure Regional (B E : Op) (L : Set I) (p s q t : I → ℤ) : Prop where
  remote : Remote B L
  support : WithinAxes B L
  leading : Remote E L
  extend : ∀ {u d v w : I → ℤ}, (∀ i ∈ L, p i = u i ∧ s i = d i) →
    (∀ i ∈ L, q i = v i ∧ t i = w i) → AgreesAway u d v w L →
      Rule B E.toLinearMap L u d v w

theorem regional (r : Rule B E.toLinearMap L p s q t)
    (a : ∀ i ∈ L, p i = p' i ∧ s i = s' i)
    (b : ∀ i ∈ L, q i = q' i ∧ t i = t' i) : Regional B E L p' s' q' t' := by
  refine ⟨r.remote,r.support,leading_far r.law r.remote r.away,?_⟩
  intro u d v w f g h
  exact r.change (fun i e => ⟨(a i e).1.trans (f i e).1,(a i e).2.trans (f i e).2⟩)
    (fun i e => ⟨(b i e).1.trans (g i e).1,(b i e).2.trans (g i e).2⟩) h

omit [Fintype I] in
theorem Remote.more (r : Remote B L) (a : L ⊆ J) : Remote B J :=
  fun i h => r i (fun m => h (a m))

omit [Fintype I] in
theorem Regional.join (m : Regional B E L p s q t) (n : Regional R G J p s q t)
    (e : Disjoint L J) : Regional (B.trans R) (E.trans G) (L ∪ J) p s q t := by
  classical
  have u : L ⊆ L ∪ J := Set.subset_union_left
  have v : J ⊆ L ∪ J := Set.subset_union_right
  have y := (m.remote.more u).chain (n.remote.more v)
  have z := (m.support.more u).chain (n.support.more v)
  refine ⟨y,z,(m.leading.more u).chain (n.leading.more v),?_⟩
  intro a b c d f g h
  let l := fun i => if i ∈ L then c i else a i
  let k := fun i => if i ∈ L then d i else b i
  have w : Rule B E.toLinearMap L a b l k :=
    m.extend (fun i t => f i (u t)) (fun i t => by simpa [l,k,t] using g i (u t))
      (fun i t => by simp [l,k,t])
  have j : Rule R G.toLinearMap J l k c d := by
    refine n.extend ?_ (fun i t => g i (v t)) ?_
    · intro i t
      have r : i ∉ L := fun x => Set.disjoint_left.mp e x t
      simpa [l,k,r] using f i (v t)
    · intro i t
      by_cases r : i ∈ L
      · simp [l,k,r]
      · simpa [l,k,r] using h i (by simp [r,t])
  exact ⟨w.law.chain j.law,z,h,y⟩

end

/-! Changing one star inside a product, without discarding terms whose other components are empty. -/
section
variable {H : Type} {S : Set H} {m : H → Set I} {e : H → I}
  {b₁ b₂ : H → Set (Ext F (I → F))} {r : H}

omit [Fintype I] [DecidableEq I] in
theorem inverse_map (b : M.map B.toLinearMap = N) : N.map B.symm.toLinearMap = M := by
  subst N
  apply le_antisymm
  · rintro _ ⟨_,⟨x,e,rfl⟩,rfl⟩
    simpa using e
  · intro x e
    exact ⟨_,⟨x,e,rfl⟩,B.symm_apply_apply x⟩

end

/-! Adding disjoint branch changes is compatible with arbitrary common prices on the axes outside them. -/
section
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}

section

def SumLocal (L : Set I) (p q : I → ℤ) :=
  ∀ p' q' : I → ℤ, (∀ i ∈ L, p i = p' i ∧ q i = q' i) →
    (∀ i ∉ L, p' i = q' i) → ∑ i, p' i = ∑ i, q' i

omit [DecidableEq I] in
theorem sum_local (e : ∑ i, p i = ∑ i, q i) (f : ∀ i ∉ L, p i = q i) : SumLocal L p q := by
  intro p' q' a g
  have d : ∑ i, (p' i - q' i) = ∑ i, (p i - q i) := by
    apply sum_congr rfl
    intro i _
    by_cases u : i ∈ L
    · rw [(a i u).1,(a i u).2]
    · rw [f i u,g i u,sub_self,sub_self]
  simpa [sum_sub_distrib,e,sub_eq_zero] using d

omit [DecidableEq I] in
theorem SumLocal.congr (e : SumLocal L p q)
    (f : ∀ i ∈ L, p i = p' i ∧ q i = q' i) : SumLocal L p' q' := by
  intro a b h v
  exact e a b (fun i r => ⟨(f i r).1.trans (h i r).1,(f i r).2.trans (h i r).2⟩) v

omit [DecidableEq I] in
theorem SumLocal.join (e : SumLocal L p q) (f : SumLocal J p q)
    (u : Disjoint L J) : SumLocal (L ∪ J) p q := by
  classical
  intro a b h v
  let y := fun i => if i ∈ L then b i else a i
  have r : ∑ i, a i = ∑ i, y i := e a y
    (fun i g => by simpa [y,g] using h i (.inl g)) (fun i g => by simp [y,g])
  rw [r]
  refine f y b ?_ ?_
  · intro i g
    have e : i ∉ L := fun z => Set.disjoint_left.mp u z g
    simpa [y,e] using h i (.inr g)
  · intro i g
    by_cases l : i ∈ L
    · simp [y,l]
    · simpa [y,l] using v i (by simp [g,l])

omit [Fintype I] in
theorem Regional.congr (e : Regional B E L p s q t)
    (f : ∀ i ∈ L, p i = p' i ∧ s i = s' i) (g : ∀ i ∈ L, q i = q' i ∧ t i = t' i) :
    Regional B E L p' s' q' t' := by
  refine ⟨e.remote,e.support,e.leading,?_⟩
  intro u d v w a b
  exact e.extend (fun i h => ⟨(f i h).1.trans (a i h).1,(f i h).2.trans (a i h).2⟩)
    (fun i h => ⟨(g i h).1.trans (b i h).1,(g i h).2.trans (b i h).2⟩)

end

/-! The equality map has the same locality as its full linear change. This justifies cancelling neighboring toggles in either order. -/
section

omit [Fintype I] in
theorem on_span (u : OnAxes L x) : x ∈ Submodule.span F
    {z : D | ∃ X : List I, (∀ i ∈ X, i ∈ L) ∧ z = term F X} := by
  induction u with
  | unit => exact Submodule.subset_span ⟨[],by simp,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ h g => exact Submodule.add_mem _ h g
  | scale _ _ h => exact Submodule.smul_mem _ _ h
  | left e u m =>
    clear u
    induction m using Submodule.span_induction with
    | mem z v =>
      obtain ⟨X,f,rfl⟩ := v
      exact Submodule.subset_span ⟨_::X,by simp [e];exact f,rfl⟩
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h g => rw [mul_add];exact Submodule.add_mem _ h g
    | smul _ _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h

omit [Fintype I] in
theorem Regional.usual (f : Regional B E L p s q t) :
    ∃ q' t', Rule B E.toLinearMap L p s q' t' := by
  classical
  refine ⟨fun i => if i ∈ L then q i else p i,fun i => if i ∈ L then t i else s i,
    f.extend (fun _ _ => ⟨rfl,rfl⟩) (fun i u => by simp [u]) (fun i u => by simp [u])⟩

theorem Regional.stays (f : Regional B E L p s q t) : WithinAxes E L := by
  obtain ⟨_,_,r⟩ := f.usual
  intro S h x a
  replace a := on_span a
  induction a using Submodule.span_induction with
  | mem z v =>
    obtain ⟨X,f,rfl⟩ := v
    exact support_of_exposure (r.law (Exposure.of_term _ _ _)) (r.support h (term_in f))
  | zero => rw [map_zero];exact .zero
  | add _ _ _ _ h g => rw [map_add];exact h.add g
  | smul c _ _ h => rw [map_smul];exact h.scale c

end

/-! An independent component carries the full and leading operators together with its old vacuum preimage and signed sums. -/
section

def rewind (B : Op) (X : List I) := B.trans (toggle F X).symm

structure BlockStep (L : Set I) (p s q t : I → ℤ) (B E : Op) (X : List I)
    (w b : ℤ) (x : D) : Prop where
  spin : Spin B
  frame : Regional B E L q t (twist X p) (twist X s)
  total : SumLocal L q (twist X p)
  belongs : ∀ i ∈ X, i ∈ L
  nodup : X.Nodup
  even : Even X.length
  cost : weight p X = w
  side : weight s X = b
  parity : b % 2 = 0
  unit : rewind B X 1 = x

theorem rewind_join (r : Remote R J) (g : WithinAxes R J)
    (m : ∀ i ∈ X, i ∉ J) (x : D) :
    rewind (B.trans R) (X++Y) x = rewind R Y (rewind B X x) := by
  simp only [rewind,LinearEquiv.trans_apply,inverse,List.reverse_append,append]
  rw [away_toggle r g (fun i e => m i (List.mem_reverse.mp e))]

omit [Fintype I] in
theorem twist_old {i : I} (r : i ∉ Y) :
    twist X p i = twist (X++Y) p i := by simp [twist,r]

omit [Fintype I] in
theorem twist_other {i : I} (r : i ∉ X) :
    twist Y p i = twist (X++Y) p i := by simp [twist,r]

theorem id_block (p s q t : I → ℤ) :
    BlockStep (F:=F) ∅ p s q t (.refl _ _) (.refl _ _) [] 0 0 1 := by
  have r : Rule (LinearEquiv.refl F D) (LinearMap.id) ∅ q t q t :=
    ⟨fun {_ _ _ _} h => h,by intro S e x h;exact h,fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩
  refine ⟨fun y => ⟨y,fun _ => rfl⟩,regional (E:=LinearEquiv.refl F D) r (fun _ _ => ⟨rfl,rfl⟩) (by simp),?_,
    by simp,List.nodup_nil,⟨0,rfl⟩,rfl,rfl,rfl,rfl⟩
  exact fun u d _ g => sum_congr rfl (fun i _ => g i (by simp))

end

/-! Combining two disjoint component histories. The raw signed costs, side balances and complete preimages compose in the same order. -/
namespace BlockStep
variable (c : BlockStep L p s q t B E X w b x)

include c

theorem place : OnAxes L x := by
  rw [← c.unit]
  exact (WithinAxes.turning c.belongs).back (Set.Subset.refl _)
    (c.frame.support (Set.Subset.refl _) .unit)

omit [Fintype I] [DecidableEq I] c in
theorem append_cost (p : I → ℤ) (X Y : List I) : weight p (X++Y) = weight p X + weight p Y := by
  simp [weight]

theorem rewind_remote : Remote (rewind B X) L :=
  c.frame.remote.chain (remote_toggle c.belongs c.nodup c.even).back

theorem rewind_lead : Remote (rewind E X) L :=
  c.frame.leading.chain (remote_toggle c.belongs c.nodup c.even).back

theorem join (g : BlockStep J p s q t R G Y w' b' y) (e : Disjoint L J) :
    BlockStep (L ∪ J) p s q t (B.trans R) (E.trans G) (X++Y) (w+w') (b+b') (x*y) := by
  have v (i) (m : i ∈ L) : i ∉ Y := fun u => Set.disjoint_left.mp e m (g.belongs i u)
  have f (i) (m : i ∈ J) : i ∉ X := fun u => Set.disjoint_left.mp e (c.belongs i u) m
  have d (i) (m : i ∈ X) : i ∉ J := Set.disjoint_left.mp e (c.belongs i m)
  refine ⟨c.spin.chain g.spin,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have a := c.frame.congr (fun _ _ => ⟨rfl,rfl⟩)
      (fun i h => ⟨twist_old (p:=p) (X:=X) (v i h),twist_old (p:=s) (X:=X) (v i h)⟩)
    exact a.join (g.frame.congr (fun _ _ => ⟨rfl,rfl⟩)
      (fun i h => ⟨twist_other (f i h),twist_other (f i h)⟩)) e
  · exact (c.total.congr (fun i h => ⟨rfl,twist_old (v i h)⟩)).join
      (g.total.congr (fun i h => ⟨rfl,twist_other (f i h)⟩)) e
  · intro i h
    exact (List.mem_append.mp h).imp (c.belongs i) (g.belongs i)
  · exact List.nodup_append.mpr ⟨c.nodup,g.nodup,fun _ h _ u a => v _ (c.belongs _ h) (a.symm ▸ u)⟩
  · rw [List.length_append];exact c.even.add g.even
  · rw [append_cost,c.cost,g.cost]
  · rw [append_cost,c.side,g.side]
  · have a := c.parity
    have z := g.parity
    omega
  · rw [rewind_join g.frame.remote g.frame.support d,c.unit]
    have z := g.rewind_remote.product (c.place.more (fun _ v => Set.disjoint_left.mp e v)) 1
    rwa [mul_one,g.unit] at z

end BlockStep

/-! A leaf needs no residual map. Its two prices and sides are twisted only when that pair participates. -/
theorem leaf_step (o : ∀ i, s i % 2 = 1) (u : j ∈ L) (m : leaf F p s j L w b x y) :
    ∃ X : List I, BlockStep L p s (twist X p) (twist X s) (LinearEquiv.refl F D)
      (LinearEquiv.refl F D) X w b x ∧ (X = [] ∨ ∃ i ∈ L, i ≠ j ∧ X = [j,i]) := by
  have r (X : List I) : Regional (LinearEquiv.refl F D) (LinearEquiv.refl F D) L
      (twist X p) (twist X s) (twist X p) (twist X s) := by
    have t : Rule (LinearEquiv.refl F D) (LinearMap.id) L
        (twist X p) (twist X s) (twist X p) (twist X s) :=
      ⟨fun {_ _ _ _} h => h,by intro S e x h;exact h,fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩
    exact regional (E:=LinearEquiv.refl F D) t (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ => ⟨rfl,rfl⟩)
  have z : b % 2 = 0 := ((leaf_exposed o).bound m).2
  rcases m with ⟨rfl,rfl,rfl,rfl⟩ | ⟨i,a,g,rfl,rfl,rfl,rfl⟩
  · exact ⟨[],⟨fun y => ⟨y,fun _ => rfl⟩,r _,sum_local rfl (fun _ _ => rfl),
      by simp,List.nodup_nil,⟨0,rfl⟩,rfl,rfl,z,rfl⟩,Or.inl rfl⟩
  · refine ⟨[j,i],⟨fun y => ⟨y,fun _ => rfl⟩,r _,sum_local rfl (fun _ _ => rfl),
      by simp [a,u],by simp [Ne.symm g],⟨1,rfl⟩,
      by simp [add_comm],by simp [add_comm],z,?_⟩,Or.inr ⟨i,a,g,rfl⟩⟩
    change (toggle F [j,i]).symm 1 = _
    rw [inverse,from_empty (by simp [g])]
    simp [term,word,basisElt]

theorem BlockStep.congr (v : BlockStep L p s q t B E X w b x)
    (f : ∀ i ∈ L, p i = p' i ∧ s i = s' i)
    (g : ∀ i ∈ L, q i = q' i ∧ t i = t' i) :
    BlockStep L p' s' q' t' B E X w b x := by
  have e (i) (u : i ∈ L) : twist X p i = twist X p' i ∧ twist X s i = twist X s' i := by
    simp [twist,(f i u).1,(f i u).2]
  refine ⟨v.spin,v.frame.congr g e,
    v.total.congr (fun i u => ⟨(g i u).1,(e i u).1⟩),v.belongs,v.nodup,v.even,?_,?_,v.parity,v.unit⟩
  · exact (Rule.reweight X p p' (fun i u => (f i (v.belongs i u)).1)).symm.trans v.cost
  · exact (Rule.reweight X s s' (fun i u => (f i (v.belongs i u)).2)).symm.trans v.side

end

end Spin

end NR53.Wedge
