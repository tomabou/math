import NR53.InitLabPeriodIssuedBands
import NR53.RibbonWalk
import NR53.QuotaTrade
import NR53.QuotaJoin
import NR53.QuotaExtract
import NR53.InitLabPeriodStaged
import NR53.InitLabPeriodArranged
import NR53.InitLabPeriodStack

/-! The support order follows from links between positive printed records only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Phys Phys.Reader Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}

section
open Bands Spin.Fold
variable {γ : Fin n → Bool} {xs ys : List (Slip F (Fin n))}

set_option maxHeartbeats 900000 in
theorem tier_ribbon (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (w : ∀ j ∈ S, Tier 0 γ h (part a j) j)
    (q : ∀ j ∈ S, Past h π p j (part a j)) (l : Roll.depth z < e) :
    ∃ xs, Written n b₀ (walk e z b₀).1 xs ∧ IssuedBands h γ a S (xs.map Bands.stamp) := by
  induction e generalizing z a p h S T b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [done (f.quiet t)]
      exact ⟨[],.empty _ _,.nil,by simp⟩
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₂ := w j v
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t x _ h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have u : AtHead z a p h S j d t := ⟨f,v,x,h₀,l₀,r₀,c⟩
      rw [step b]
      obtain ⟨xs,m₁,f₁⟩ := ih (b₀:=b₀) (u.inner a₀) j₀ (fun _ m => (t₂.at_child c a₀ m).1)
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) (by omega)
      obtain ⟨ys,m₂,f₂⟩ := ih (b₀:=push z (walk e (kids z) b₀).1) u.rest
        (fun _ h => g _ h.1) (fun _ h => w _ h.1) (fun _ h => q _ h.1) (by omega)
      obtain ⟨d₀,r₁⟩ := f₁.root t₂ c a₀
      refine ⟨_,(m₁.raise u).join m₂,?_⟩
      rw [List.map_append]
      exact IssuedBands.merge (u.points.exists_at _ u.fixed) v d₀ r₁ f₂

theorem tier_trace (t : ∀ i, TrueDepth (h i)) (e : ∀ i, i ∈ L ↔ a i ∈ L)
    (d : ∀ i ∉ L, (h i).2.1 = 0) (m : ∀ i, a (a i) = a i) (q : Roll.Shows z s p h a)
    (y : ∀ k ∈ centers a L, Shelf s p h k (part a k) (T k))
    (w : ∀ k ∈ centers a L, Tier 0 γ h (part a k) k) :
    ∃ xs, Branched.Reduce.Stack n (extract z) xs ∧ Bands.Ribbon γ L (xs.map Bands.stamp) := by
  have f (k) (_ : k ∈ centers a L) : Past h (startPrices h a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have l : a ⁻¹' centers a L = L := Set.ext fun i =>
    ⟨fun g => (e _).mpr g.1,fun b => ⟨(e _).mp b,m i⟩⟩
  have c : Covers z a p h (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m i⟩)
  obtain ⟨xs,g,r⟩ := tier_ribbon (b₀:=Phys.Reader.Collect.start z) c y w f (Nat.lt_succ_self _)
  have j := g.length
  change 0+xs.length = (extract z).1 at j
  rw [Nat.zero_add] at j
  exact ⟨xs,⟨j.symm,g.has _ (.refl _)⟩,l ▸ r.list⟩

end

/-! A unary branch needs a link only when its child has positive height. -/
section
open Spin.Fold
variable {xs ys zs : List (Slip F (Fin n))}
variable {γ : Fin n → Bool}
open Packing

section
variable (m : AtHead z a p h S j d t)
variable (r₀ : d.Inside s j (part a j) P)
variable (tr : Tier 0 γ h (part a j) j)

include m r₀ tr

theorem trade_tier (o : ∃ i ∈ part a j, i ≠ j)
    (y : Under (part a j) (flag a j d t::xs)) (l : ample (flag a j d t::xs))
    (w : Exposes d.pin (centers d.pin (part a j)) d.old xs)
    (c : sizeTwo xs + quota γ d.old (centers d.pin (part a j)) ≤ 10*Collect.extent (part a j)) :
    sizeTwo (flag a j d t::xs) + Collect.reserve γ h j ≤ 10*Collect.extent (part a j) := by
  have u := sizeTwo_add (flag a j d t) xs
  have v : Collect.reserve γ h j ≤ 4 := by
    rw [Collect.reserve,ite_eq_right (m.points.exists_at j m.fixed).ne']
    split <;> omega
  let k := d.pin j
  have g : k ∈ centers d.pin (part a j) := r₀.child _ m.fixed
  by_cases e : centers d.pin (part a j) = {k}
  · rw [e,quota_one] at c
    by_cases b : IndexStack.wide k (part a j)
    · by_cases f : (d.old k).2.1 = 0
      · rw [Collect.reserve,ite_eq_left f] at c
        omega
      have link := (tr.at_child m.points r₀ g).2 (Nat.pos_of_ne_zero f)
      have cover := m.cover r₀
      rw [e] at cover
      rw [show part d.pin k = part a j from cover] at link
      rcases link b (fun _ q _ => q) with a₀|⟨g₀,w₀⟩
      · have d₀ : part d.pin k = part a j := by
          have h := m.cover r₀
          rw [e] at h
          exact h
        obtain ⟨c₀,ys,y₀,b₀,g₀⟩ := w k e g.2 (Nat.pos_of_ne_zero f)
        have i : Joins (flag a j d t) c₀ :=
          ⟨a₀.symm.trans b₀.symm,d₀.symm.trans g₀.symm⟩
        rw [sizeTwo_join y₀ i]
        rw [Collect.reserve,ite_eq_right f,a₀] at c
        rw [Collect.reserve,ite_eq_right (m.points.exists_at j m.fixed).ne']
        exact c
      rw [Collect.reserve,ite_eq_right f,ite_eq_left g₀] at c
      rw [Collect.reserve,ite_eq_right (m.points.exists_at j m.fixed).ne',w₀]
      simp only [Bool.false_eq_true,ite_false]
      omega
    have p : 1 ≤ Collect.extent (part a j) :=
      card_pos.mpr ⟨j,axes_mem.mpr m.fixed⟩
    have s : ∃ i ∈ part a j, i ≠ k := by
      by_cases h : j = k
      · rw [← h];exact o
      exact ⟨_,m.fixed,h⟩
    have := small_six y l g.1 b s
    omega
  have := quota_many g e γ d.old
  omega

end

/-! Sum the disjoint contributions of the two portions of the postorder walk. -/
theorem tier_reattach (m : AtHead z a p h S j d t)
    (r : d.Inside s j (part a j) P) (o : ∃ i ∈ part a j, i ≠ j)
    (tr : Tier 0 γ h (part a j) j)
    (v : CompactTape γ d.pin d.old (centers d.pin (part a j)) b₀ b₁)
    (u : CompactTape γ a h (S \ {j}) (push z b₁) b₂) :
    CompactTape γ a h S b₀ b₂ := by
  obtain ⟨xs,c,g,q,w,l⟩ := v
  obtain ⟨ys,c',g',q',_,l'⟩ := u
  rw [m.cover r] at g l
  have j₀ : Under (part a j) (flag a j d t::xs) := by
    intro z b
    rcases List.mem_cons.mp b with rfl|k
    · exact ⟨m.fixed,Set.Subset.refl _⟩
    exact g _ k
  have a₀ : ample (flag a j d t::xs) := by
    intro z b
    rcases List.mem_cons.mp b with rfl|k
    · exact o
    exact q _ k
  refine ⟨_,(c.push m).next c',?_,?_,one_group m.mem g',?_⟩
  · intro v e
    rcases List.mem_append.mp e with y|y
    · exact ⟨(g' _ y).1,fun _ h => ((g' _ y).2 h).1⟩
    exact ⟨(j₀ _ y).1,fun _ h => m.here ((j₀ _ y).2 h)⟩
  · intro z b
    exact (List.mem_append.mp b).elim (q' _) (a₀ _)
  have d : Disjoint (a ⁻¹' (S \ {j})) (part a j) :=
    Set.disjoint_left.mpr fun _ g h => g.2 h
  rw [sizeTwo_branch g' j₀ d,extent_take m.mem,quota_take m.mem]
  have y := trade_tier m r tr o j₀ a₀ w l
  omega

/-! The number of retained records is at most ten per axis. -/
theorem tier_extract (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (q : ∀ j ∈ S, Past h π p j (part a j)) (tr : ∀ j ∈ S, Tier 0 γ h (part a j) j)
    (l : Roll.depth z < e) :
    CompactTape γ a h S b₀ (walk e z b₀).1 := by
  induction e generalizing z a p h S T b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [done (f.quiet t)]
      have size : Collect.extent S ≤ Collect.extent (a ⁻¹' S) := by
        exact card_le_card (fun j u => axes_mem.mpr (show a j ∈ S by
          rw [show a j = j from (g _ (axes_mem.mp u)).held]
          exact axes_mem.mp u))
      have o : sizeTwo ([] : List (Slip F (Fin n))) + quota γ h S ≤ 10*Collect.extent (a ⁻¹' S) := by
        rw [show sizeTwo ([] : List (Slip F (Fin n))) = 0 from rfl]
        have := quota_hi γ h S
        omega
      refine ⟨[],.nil b₀,by simp [Under],by simp [ample],?_,o⟩
      intro j g b e
      exact (t j (by rw [g,b];simp)).not_gt e |>.elim
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t x other h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have u : AtHead z a p h S j d t := ⟨f,v,x,h₀,l₀,r₀,c⟩
      have s₁ := ih (b₀:=b₀) (u.inner a₀) j₀
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) (fun _ w => ((tr j v).at_child c a₀ w).1) (by omega)
      have s₂ := ih (b₀:=push z (walk e (kids z) b₀).1) u.rest
        (fun _ h => g _ h.1) (fun _ h => q _ h.1) (fun _ h => tr _ h.1) (by omega)
      rw [step b]
      exact tier_reattach u a₀ other (tr j v) s₁ s₂

theorem tier_count (m : View A root h a B u) (t : ∀ i, TrueDepth (h i))
    (e : ∀ i, i ∈ L ↔ a i ∈ L) (d : ∀ i ∉ L, (h i).2.1 = 0)
    (q : Roll.Shows z s p h a)
    (y : ∀ k ∈ centers a L, Shelf s p h k (part a k) (T k))
    (tr : ∀ k ∈ centers a L, Tier 0 γ h (part a k) k) :
    (Branched.Reduce.Duo.pass n (extract z)).1 ≤ 10*n := by
  have f (k) (_ : k ∈ centers a L) : Past h (startPrices h a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have c : Covers z a p h (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m.fixed i⟩)
  have r : CompactTape γ a h (centers a L) (Phys.Reader.Collect.start z) (extract z) :=
    tier_extract c y f tr (Nat.lt_succ_self _)
  obtain ⟨xs,x,_,_,_,l⟩ := r
  have s : (extract z).1 = xs.length := x.size.trans (zero_add _)
  have p := Branched.Reduce.Duo.pass_ok (n:=n) (t:=extract z) (xs:=xs) ⟨s,x.reads (extract z) (.refl _)⟩
  exact p.1.trans_le ((Nat.le_add_right (sizeTwo xs) _).trans (l.trans
    (Nat.mul_le_mul_left 10 (extent_le _))))

end

end

/-! After omitting the virtual leaf cards all positive children retain their links. -/
section
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}

theorem Depicted.tier (r : Depicted c t₁ s p u j L A)
    (a : RealPins c t₁) (d : CorrectDepth u L) (y : EncodedBy c u j L g)
    (len : ∀ i ∈ L, (g i).2.1 = (u i).2.1 - (if c.virtual i.val then 1 else 0))
    (r₀ : Tier (fun i : Fin n => if c.virtual i.val then 1 else 0) γ u L j) :
    Tier 0 γ g L j := by
  induction r generalizing g with
  | @pair p u j L id h other z role =>
    refine .flat h r₀.thin.small ?_
    intro i m
    rw [← (y i m).height,clippedAt,clip_height,(d i m).head.mp (z i m),Nat.zero_sub]
  | @cut p u j L w =>
    refine .flat w.held r₀.thin.small ?_
    intro i m
    rw [← (y i m).height,(virtual_flag w m).2];rfl
  | @node p u j L B t A Q h k w₀ l b pts info lower same place valid _ _ ih =>
    obtain ⟨q,_⟩ := compress_points info pts
      (fun i m => (lower i m).positive a (d.lower pts info m)) y
    have child (k) (m : (childAt g L k).Nonempty) : k ∈ centers B.pin L := by
      obtain ⟨i,f,e⟩ := m
      have u : B.pin i = k := Fin.ext ((q.head _ f).symm.trans e)
      exact u ▸ info.child _ f
    have prev (i) (m : i ∈ L) :
        ((compressedPlate c B).old i).2.1 =
        (B.old i).2.1 - (if c.virtual i.val then 1 else 0) := by
      rw [(pts.from_old _ m).height,(q.from_old _ m).height]
      change (g i).2.1 - 1 = (u i).2.1 - 1 - _
      rw [len i m]
      omega
    refine .more h r₀.thin.small q.exists_at
      (fun i m => (q.head i m).trans_lt (B.pin i).isLt) ?_ ?_
    · intro k m
      have e := child _ m
      rw [Bands.branch_eq q (compressed_inside info) e]
      have w := ih k e (d.lower pts info e) (compressed_children (c:=c) info e)
        (fun i v => prev i (info.subset k e v)) (r₀.at_child pts info e).1
      apply w.change
      intro i t
      exact Or.inr (q.from_old i (info.subset k e t))
    intro k pin height z m
    have e : k ∈ centers B.pin L := by
      obtain ⟨i,_,f,_⟩ := z
      exact child _ ⟨i,f⟩
    rw [Bands.branch_eq q (compressed_inside info) e] at z m
    have t := prev k pin.1
    rw [(q.from_old k pin.1).height] at t
    apply (r₀.at_child pts info e).2 _ z m
    change 0 < (Pile.pop (g k)).2.1 at height
    rw [t] at height
    exact Nat.sub_pos_iff_lt.mp height

/-! The normalized source and its size bound use only inheritance for visible records. -/
section

namespace Physical

theorem ordered_support (r : Physical w c a s p L Q t₁ C D f x₀)
    (q : Roll.Shows (Roll.layer (c.strip x₀)) s p (piles n (c.strip x₀)) a)
    (o : ∀ k ∈ centers a L, Tier (fun i : Fin n => if c.virtual i.val then 1 else 0) γ (piles n x₀) (part a k) k) :
    Branched.Organized γ (extract (Roll.layer (c.strip x₀))) := by
  refine ⟨L,tier_trace (T:=fun i => Recover.forget (Q i))
    (Stock.strip_depth r.width r.depth) r.alive r.unused r.board.fixed q
    (fun k h => (r.sketch h).shelf r.cast.real) ?_⟩
  intro k h
  exact (r.scenes k h).tier r.cast.real (fun i _ => r.depth i) (r.encodes h)
    (fun i _ => by rw [Stock.strip_at r.width,clip_height]) (o _ h)

end Physical

theorem Stock.source_of_arranged (z : Stacked R x₀ pieces)
    (r : Physical w c (Wedge.home R) (Front.paint n x₀.1.1) (axisPrice n x₀)
      L Q t₁ C D₀.B f x₀)
    (o : Arranged n c x₀) (t : ∀ i, Pile.Sums i.val (piles n x₀ i)) :
    Repair.Actual.Observed.Source n x₀.1.1.1.1.1.2 (c.strip x₀) := by
  refine ⟨Prod.ext z.root.data.length rfl,r.rapid (roll_shows c z) t,
    r.ordered_support (roll_shows c z) ?_⟩
  intro k e
  rw [Phys.Reader.segment R e.2]
  have a := (arranged_iff z.root.data).mp o (R.ofAxis k)
  rw [show R.hub (R.ofAxis k) = k from e.2] at a
  have b : Hubs.side (small n x₀.1.1.1.1.1.2) = rowBits n x₀.1.1.1.1.1.2 := by
    ext i; simp [Hubs.side,small,rowBits]
  rw [b] at a
  exact a

theorem Physical.arranged_quota {κ : Replace.Packet F} (r : Physical w c a s p L Q t₁ C D f x₀)
    (q : Roll.Shows (Roll.layer (c.strip x₀)) s p (piles n (c.strip x₀)) a)
    (o : ∀ k ∈ centers a L, Tier (fun i : Fin n => if c.virtual i.val then 1 else 0) γ (piles n x₀) (part a k) k)
    (t : Reduce.Peel.Trace n (extract (Roll.layer (c.strip x₀))) κ) :
    κ.1 ≤ 10*n := by
  refine (Repair.Actual.Observed.trace_bound t).trans (tier_count
    (T:=fun i => Recover.forget (Q i)) (γ:=γ) r.view (Stock.strip_depth r.width r.depth)
    r.alive r.unused q (fun k h => (r.sketch h).shelf r.cast.real) ?_)
  intro k h
  exact (r.scenes k h).tier r.cast.real (fun i _ => r.depth i) (r.encodes h)
    (fun i _ => by rw [Stock.strip_at r.width,clip_height]) (o _ h)

end

end

end NR53.Branched.Rescan.Period
