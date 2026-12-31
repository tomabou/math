import NR53.WideLabPackHistoryPay
import NR53.InitLabPeriodBroad
import NR53.WideLabHiddenSource
import NR53.CollectJob
import NR53.TieLabObserveResult

/-! Each positive old lower cell is an original level cell, independently of how the shelf is interpreted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Pack
open Finset Matrix Skew Front Phys Phys.Reader Phys.Reader.Collect Phys.Bands.Level
open Branched.Rescan.Period Spin.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H D d r e : ℕ} {z : Roll.Layer F}
  {i j k : Fin n} {γ : Fin n → Bool} {lit : Mem Bool}
  {xs ys : List (Slip F (Fin n))} {κ τ : Replace.Packet F} {L : Set (Fin n)}
  {S : Set (Fin n)} {t : ℕ} {T : Fin n → FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {s p π : Fin n → ℤ} {u g : Fin n → Pile F}
  {P : FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}

def Situated (x : Cabinet F) (u : Fin n → Pile F) (L : Set (Fin n)) (j : Fin n) :=
  ∃ d, L = cell x d j ∧ ∀ i ∈ L, Pile.Same (u i) (past x d i)

theorem Situated.broad (q : Situated x u L j) (h : Bound.Broad n x)
    (t : B.Points u L) (z : j ∈ L) : ¬Tiny L := by
  obtain ⟨d,rfl,w⟩ := q
  apply h _ _ z
  have y := (t.change (fun i f => .inr (w i f))).exists_at _ z
  rw [past_depth] at y
  omega

theorem Situated.child (q : Situated x u L j) (v : Verified x C root s)
    (t : B.Points u L) (b : B.Inside s j L P) (y : k ∈ centers B.pin L) :
    Situated x B.old (B.cell k) k := by
  obtain ⟨d,rfl,w⟩ := q
  have t₀ := t.change (fun i f => .inr (w i f))
  have m : k ∈ cell x (d+1) k := by
    refine ⟨?_,?_⟩
    · have a := t₀.exists_at _ y.1
      rw [past_depth] at a
      omega
    rw [← next_label x k,t₀.head _ y.1,y.2]
  obtain ⟨_,r⟩ := child_cell (v.layer d) y.1 m t₀ b
  refine ⟨d+1,r.symm,fun i h => ?_⟩
  rw [past_lower]
  exact t₀.from_old _ (b.subset _ y h)

theorem situated_root (v : Verified x C root s) (b : r ≤ n)
    (h : j ∈ Hidden.roots n (tables n r D H x)) :
    let a := tables n r D H x
    Situated x (Hidden.core n a x) (part (Hidden.group a) j) j := by
  obtain ⟨d,c,w⟩ := Hidden.tag v b h.1
  rw [show Hidden.group (tables n r D H x) j = j from h.2] at c
  simp only [Hidden.group_eq v b c]
  exact ⟨d,rfl,fun i t => by
    rw [(Hidden.same v b c t).2.2.2]
    exact .refl _⟩

/-! The collected packet has no thin positive records, has every pivot in its zone, and only refers to the chosen lower forest. -/
def SoundRows (L : Set (Fin n)) (ω : Replace.Packet F) :=
  ∀ k < ω.1, CheckRow (Branched.orderTag n ω) k ∧
    ¬Tiny (Branched.Reduce.Peel.zone n ω k) ∧
    ∃ j ∈ L, (ω.2.1.2 k).1 = j.val ∧ (Branched.orderTag n ω).zone k j

theorem SoundRows.cons (u₀ : SoundRows L b₀) (f : AtHead z a p u S j B t)
    (b : B.Inside s j (part a j) P) (e : ¬Tiny (part a j)) (m : j ∈ L) :
    SoundRows L (Collect.push z b₀) := by
  intro k h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with q|rfl
  · obtain ⟨v,v₁,j,r,e₁,t₁⟩ := u₀ k q
    have w := Prefix.append z b₀
    have eq : (Branched.orderTag n (Collect.push z b₀)).col k =
        (Branched.orderTag n b₀).col k := by
      funext i
      rw [column_at _ h,column_at _ q,w.rows _ q]
    have y : (Branched.orderTag n (Collect.push z b₀)).flags k =
        (Branched.orderTag n b₀).flags k := w.flags _ q
    refine ⟨?_,?_,j,r,?_,?_⟩
    · unfold CheckRow
      simp only [Archive.zone,eq,y]
      exact v
    · have a : Branched.Reduce.Peel.zone n (Collect.push z b₀) k =
          Branched.Reduce.Peel.zone n b₀ k := by
        change {i : Fin n | ((Collect.push z b₀).2.1.2 k).2.2.2.2 i.val = true} = _
        rw [w.flags _ q]
        rfl
      rwa [a]
    · rw [w.flags _ q,e₁]
    rw [Archive.zone,y]
    exact t₁
  have v := f.entry (π:=p) (s:=s) (A₀:=LinearEquiv.refl F (Ext F (Fin n → F)))
    (b₀:=b₀) (Prefix.refl _)
  have r : Branched.Reduce.Peel.zone n (Collect.push z b₀) b₀.1 = part a j :=
    Set.ext v.area
  exact ⟨checked_row v (pinned b f.fixed) (fun _ t => ite_eq_right t),r.symm ▸ e,
    j,m,v.pin,(v.area j).mpr f.fixed⟩

/-! The recursive lower read preserves the support and register invariant at each push. -/
section
open Phys.Roll

theorem sound_walk (vv : Verified x C root s) (broad : Bound.Broad n x)
   (f : Covers z a p u S)
    (g : ∀ j ∈ S, Shelf s p u j (part a j) (T j))
    (q : ∀ j ∈ S, Past u π p j (part a j))
    (tr : ∀ j ∈ S, Situated x u (part a j) j)
    (sub : ∀ j ∈ S, part a j ⊆ L)
    (z₀ : SoundRows L b₀)
    (l : Roll.depth z < d) :
    SoundRows L (Collect.walk d z b₀).1 := by
  induction d generalizing z a p u S T b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (u i).2.1 = 0
    · rw [Collect.done (f.quiet t)]
      exact z₀
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ B t x₁ other h₁ l₀ r₀ c a₀ j₀ _ z₀' =>
      have k : AtHead z a p u S j B t := ⟨f,v,x₁,h₀,l₀,r₀,c⟩
      have s₁ := ih (b₀:=b₀) (k.inner a₀) j₀
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) (fun _ w => (tr j v).child vv c a₀ w)
        (fun _ h => Set.Subset.trans (a₀.subset _ h) (sub j v)) z₀ (by omega)
      have s₂ := ih (b₀:=Collect.push z (Collect.walk e (kids z) b₀).1) k.rest
        (fun _ h => g _ h.1) (fun _ h => q _ h.1) (fun _ h => tr _ h.1)
        (fun _ h => sub _ h.1) (s₁.cons k a₀ ((tr j v).broad broad c x₁) (sub j v x₁))
        (by omega)
      rw [Collect.step b]
      exact s₂

theorem sound_packet (v : Verified x C root s) (broad : Bound.Broad n x) (b : r ≤ n)
    (h : x.1.1.1.1.1 = (n,r)) (q : s = Branched.tones n r) (D H : ℕ) :
    let a := tables n r D H x
    SoundRows (Hidden.area n a) (Collect.extract (Roll.layer (Hidden.keep a x))) := by
  obtain ⟨T,g,l⟩ := Hidden.directory v b h q D H
  let a := tables n r D H x
  let z := Roll.layer (Hidden.keep a x)
  refine sound_walk (b₀:=Collect.start z) v broad (Hidden.held v b h q D H)
    (fun j hj => (l j hj).1) (fun j hj => (l j hj).2.2.2)
    (fun j hj => situated_root v b hj) ?_ ?_ (Nat.lt_succ_self _)
  · intro j g k w
    exact (Set.ext_iff.mp (Hidden.whole v b D H) k).mp (by
      change Hidden.group a k ∈ Hidden.roots n a
      rwa [show Hidden.group a k = j from w])
  intro k y
  exact (Nat.not_lt_zero k y).elim

end

/-! The active lower packet is already wide. The probes refer to the uncompressed thin inputs, before any numerical change of basis. -/
section
open Branched Branched.Reduce
open NR53.Repair.Actual.Observed

theorem untiny (u : Read (orderTag n κ) 0 xs)
    (g : ∀ k < xs.length, ¬Tiny (Peel.zone n κ k)) :
    ∀ b ∈ xs.map Bands.stamp, ¬Tiny b.1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at u
    rw [List.map_cons,List.forall_mem_cons]
    have v := g xs.length (Nat.lt_succ_self _)
    have w : Peel.zone n κ xs.length = a.domain := Set.ext u.1.area
    rw [w] at v
    exact ⟨v,ih u.2 (fun k h => g k (Nat.lt_succ_of_lt h))⟩

theorem SoundRows.organized (v : SoundRows L κ) (u : Organized (rowBits n r) κ) :
    Bands.Compact n (lights n r) κ := by
  obtain ⟨S,xs,p,y⟩ := u
  have h : Bands.colors n (lights n r) = rowBits n r :=
    funext fun i => tab_in false (fun j => decide (j < r)) i.isLt
  exact ⟨S,xs,p,by rwa [h],untiny p.2 (fun k g => (v k (g.trans_eq p.1.symm)).2.1)⟩

theorem thin_reads (g : Rapid.Good n (Roll.layer x)) :
    Balance.Uses n (Collect.extract (Roll.layer x)) (Uncut.thin x).2 := by
  obtain ⟨xs,v,w⟩ := Balance.trace g
  refine ⟨xs,v,?_⟩
  intro i
  change Balance.Fits i (Balance.probe (Uncut.thinPile _)) _ _
  rw [thin_probe]
  exact Balance.aligned g (w i)

theorem sound_history (v : Verified x C root s) (broad : Bound.Broad n x) (b : r ≤ n)
    (h : x.1.1.1.1.1 = (n,r)) (q : s = tones n r) (D H : ℕ)
    (w : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val)) :
    let a := tables n r D H x
    let y := Hidden.keep a x
    let ω := Collect.extract (Roll.layer y)
    SoundRows (Hidden.area n a) ω ∧ Checked n ω ∧ Bands.Compact n (lights n r) ω ∧
      Balance.Uses n ω (Uncut.thin y).2 := by
  have u := Hidden.source v b h q D H w
  have g := sound_packet v broad b h q D H
  exact ⟨g,fun i h => (g i h).1,g.organized u.organized,thin_reads u.rapid⟩

end

end NR53.Wedge.Spin.Deferred.Ledger.Pack
