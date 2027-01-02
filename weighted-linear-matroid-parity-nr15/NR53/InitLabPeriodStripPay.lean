import NR53.InitLabPeriodPaperSame
import NR53.InitLabPeriodRedo

/-! The physical wall realizes a positive parent. The same lift pushes every selected support to its tagged parent value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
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

set_option maxHeartbeats 900000 in
theorem Paper.raise (o : ∀ i, s i % 2 = 1) (pos : 0 < t)
    (v : ∀ i ∈ L, p i = stretch B.price j t i) (l : j ∈ L)
    (h₀ : Children C w.root j L B f f') (r : B.Inside s j L (Recover.forget A))
    (e : Realizes (stretch B.price j t) s (Recover.forget A) (stars F j L))
    (eq : ∀ k ∈ centers B.pin L, Recover.forget (Q k) = B.parts k)
    (back : Takes (Use Q (centers B.pin L)) A (Spin.single j (vector j B L) (wall B L)))
    (m : Paper w c B.pin π B.price s L (Use Q (centers B.pin L)) (blocked B.pin C) f' b₀ b₁)
    (h : ∀ i ∈ L, a i = j)
    (store : ∀ (ω : Replace.Packet F), Prefix (Collect.push z b₁) ω → ∀ G : Op,
      (Branched.orderTag n ω).Known b₁.1 L π B.price s t j (vector j B L) G) :
    Paper w c a π p s L A C f b₀ (Collect.push z b₁) := by
  obtain ⟨v₀,X,P,D,y₀,rfl,k,f₁,_,k₀,q,x,y⟩ := m
  have b := (k₀ b₁ (.refl _)).taped.built
  have v₁ : 0 < (t:ℤ) := by exact_mod_cast pos
  have y₁ := wall_law r
  have g := approved r
  rw [same_parts eq] at q
  have raw := same_local b.good.located q r
  have u₀ := earlier_span o y₁ g v₁ b.good.sound raw e
  have e₀ := Prefix.append z b₁
  let P' := Spin.installed P B.price (wall B X.zone) j (vector j B X.zone)
  let D' := D.trans (liftAt (wall B X.zone) j (vector j B X.zone) (pinned r l))
  refine ⟨v₀.trans e₀,.rise t X,P',D',?_,rfl,k.lift,?_,fun _ g _ t _ => ⟨g,t⟩,?_,?_,
    local_sample h₀ r x l,y.ascend (pinned r l) back⟩
  · rw [Upper.nodes,← Nat.add_assoc,y₀]
    rfl
  · intro i j m
    exact (h i m.1).trans (h j m.2).symm
  · intro ω t₁
    have r₀ : Upper.Kept (Branched.orderTag n ω).Known false b₀.1 (.rise t X) w.root π
        (stretch B.price j t) s P' D' := by
      refine .raise (k₀ _ (e₀.trans t₁)) v₁ l g y₁ (fun _ g => wall_miss g) ?_
        (fun _ w => ite_eq_right w) (by simp)
        (fun _ l => installed_valid o y₁ g b.good.sound u₀ l) ?_
      · intro i k t
        have z : i ∈ X.zone ∧ k ∈ X.zone := Structure.member t
        rw [wall_at z.1 z.2,r.distinct _ z.1 _ z.2 (f₁ _ _ t)]
      · rw [y₀]
        exact store _ t₁ _
    exact .adjust r₀ o (fun i h => ⟨rfl,(v i h).symm,rfl,rfl⟩)
  intro w x
  exact (installed_raw w x).trans (raw w x).symm

/-! Along the actual depth-first traversal, the disjoint support description and the costing recurrence advance together. -/
set_option maxHeartbeats 1100000 in
theorem Paper.records (cfg : Casts w c t₁ π s) (o : ∀ i, s i % 2 = 1)
    (h : Covers z a p g S)
    (v : ∀ j ∈ S, Sketch c t₁ s p g j (part a j) (Q j))
    (t : ∀ j ∈ S, Phys.Tree C w.root g j (part a j) f)
    (roots : ∀ j ∈ S, ∀ i ∈ part a j, savedName (g i) j.val 0 = (w.root i).val)
    (q : ∀ j ∈ S, Past g π p j (part a j)) (l : Roll.depth z < e) :
    Paper w c a π p s (a ⁻¹' S) (Use Q S) (blocked a C) f b₀ (walk e z b₀).1 ∧
      (walk e z b₀).2 + b₀.1*(2*n+8) = (walk e z b₀).1.1*(2*n+8)+n+3 := by
  induction e generalizing z a p g S Q f b₀ with
  | zero => omega
  | succ e ih =>
    by_cases d : ∀ i, a i ∈ S → (g i).2.1 = 0
    · rw [done (h.quiet d)]
      exact ⟨Paper.quiet cfg o v t roots q d,by simp only [h.size];omega⟩
    obtain ⟨b,i,m,t₀,h₀⟩ := h.choose d
    have y := less i h.size ((h.head i m).trans h₀.symm)
      (by rw [(h.old i m).height];exact t₀)
    set j := a i
    have t₂ := t j m
    have t₃ := q j m
    have gs := (v j m).picture cfg.real
    generalize eq : Q j = A at gs
    cases gs with
    | pair _ _ z => exact (t₀.ne' (z i rfl)).elim
    | cut z => exact (t₀.ne' (z i rfl)).elim
    | @node _ _ B t₄ A Q₁ x h₁ l₀ r₀ d a₀ j₀ e₀ z₀ back =>
      have u : AtHead z a p g S j B t₄ := ⟨h,m,x,h₀,l₀,r₀,d⟩
      obtain ⟨w',v'⟩ := t₂.opened d a₀
      rw [Collect.step b]
      have p₀ := u.inner a₀
      have roots' (k) (b : k ∈ centers B.pin (part a j)) (i) (r : i ∈ B.cell k) :
          savedName (B.old i) k.val 0 = (w.root i).val := by
        have g := a₀.subset _ b r
        exact (bottom_before d g r).symm.trans (roots j m i g)
      obtain ⟨f₁,m₁⟩ := ih (b₀:=b₀) p₀ j₀ v'.trees roots'
        (fun _ w => t₃.previous d a₀ l₀ r₀ w) (by omega)
      rw [cells a₀] at f₁
      have r₁ := Paper.raise (a:=a) (z:=z) o h₁ r₀ x v' a₀ z₀ e₀ back f₁
        (fun _ v => v) (fun _ h _ => u.entry h)
      rw [← eq] at r₁
      obtain ⟨f₂,m₂⟩ := ih (b₀:=Collect.push z (walk e (kids z) b₀).1) u.rest
        (fun _ h => v _ h.1) (fun _ h => t _ h.1)
        (fun _ h => roots _ h.1) (fun _ h => q _ h.1) (by omega)
      refine ⟨Paper.next o m v cfg.real r₁ f₂,?_⟩
      dsimp only
      rw [h.size]
      have t₄ (y : Replace.Packet F) :
          (Collect.push z y).1 * (2*n+8) = y.1*(2*n+8) + (2*n+8) := Nat.succ_mul _ _
      rw [t₄] at m₂
      omega

/-! The global extraction interface keeps the physical board, hidden flags, stage labels, and selected axes on one postorder. -/
structure Screen (w : Casting n m) (c : Stock F) (a : Fin n → Fin n)
    (π p s : Fin n → ℤ) (L : Set (Fin n)) (A : Tagged F (Fin n) (Fin (m+n)))
    (C D : Matrix (Fin n) (Fin n) F) (z : Layer F)
    (X : Upper (Fin n)) (P : FamilyOut F (Fin n)) (A₀ : Op) : Prop where
  tape : Upper.Kept (Branched.orderTag n (extract z)).Known false 0 X w.root π p s P A₀
  length : (extract z).1 = X.nodes
  time : (result z).2 = X.nodes*(2*n+8)+n+3
  cover : X.zone = L
  lower : Markers w c π s X
  direct : ∀ i j, X.full.together i j → a i = a j
  converse : ∀ i ∈ L, ∀ j ∈ L, a i = a j → X.full.together i j
  outside : ∀ i ∉ L, π i = p i
  silent : ∀ i j, X.full.together i j → D i j = 0
  stored : ∀ v : Alt D, Spin.physical (forestForm (matrixForm v) A₀) = C
  choices : Explains w.atom L A₀ A

theorem Screen.openAt (r : Screen w c a π p s L A C D z X P A₀) (v : Alt D) :
    Spin.Blank X.full (matrixForm v) :=
  fun i j t => (matrix_at v i j).trans (r.silent i j t)

/-! The actual name stored at the bottom remains the exposed leaf pin after omitting the virtual marker. -/
theorem Depicted.names (r : Depicted c t₁ s p u j L A)
    (a : RealPins c t₁) (d : CorrectDepth u L) (y : EncodedBy c u j L g) :
    ∀ i ∈ L, savedName (u i) j.val 0 = savedName (g i) j.val 0 := by
  induction r generalizing g with
  | @pair p u j L id h other z role =>
    intro i m
    have v := (d i m).head.mp (z i m)
    have q := (y i m).height
    rw [clippedAt,clip_height,v,Nat.zero_sub] at q
    simp [savedName,v,← q]
  | @cut p u j L w =>
    intro i m
    obtain ⟨t,_,v⟩ := w.full
    have u₀ : (u i).2.1 = 1 := (v i m).height
    have v₀ := (y i m).height
    rw [(virtual_flag w m).2] at v₀
    change 0 = (g i).2.1 at v₀
    rw [savedName,savedName,u₀,ite_eq_left v₀,ite_eq_right (by decide),
      (v i m).cells _ (by omega)]
    simp [virtualPile,Pile.add,blankPile]
  | @node p u j L B t A Q h k w₀ l b pts info lower same place valid _ _ ih =>
    obtain ⟨q,_⟩ := compress_points info pts
      (fun i m => (lower i m).positive a (d.lower pts info m)) y
    intro i m
    have f := info.child _ m
    rw [bottom_before pts m (b:=B.pin i) rfl,bottom_before q m (b:=B.pin i) rfl]
    exact ih _ f (d.lower pts info f) (compressed_children (c:=c) info f) _ rfl

/-! Removing the bottom marker costs a scan only on virtual columns. The code reads and writes individual pile entries and reuses the others. -/
section
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
namespace Stock

def stripAt (c : Stock F) (x : Cabinet F) (i : ℕ) :=
  clipped i (c.virtual i) (x.2 i)

def strip (c : Stock F) (x : Cabinet F) : Cabinet F :=
  (x.1,tab (blankPile F) c.1.1.1 (c.stripAt x))

abbrev Stripping (F : Type) := Stock F × Cabinet F

theorem pay_strip_at (x : I → Stripping F × ℕ) (b : Budget T₀)
    (l : ∀ i, (x i).1.1.virtual (x i).2 = true →
      (((x i).1.2.2 (x i).2).2.1:ℝ) ≤ T₀ i) :
    Paid F x (fun i => (x i).1.1.stripAt (x i).1.2 (x i).2) T₀ := by
  have a := Fixed.var (F:=F) (X:=Stripping F × ℕ)
  have v := Fixed.var (F:=F) (X:=((Stripping F × ℕ) × ℕ) × Pile F)
  have z := a.fst.snd.snd.get a.snd
  have d := z.snd.fst.dec (.num 1)
  have y := v.fst.fst
  have r := y.fst.snd.snd.get y.snd
  have f := fixed_restore y.snd r
    ((r.snd.fst.dec (.num 1)).dec (v.fst.snd.inc (.num 1))) v.snd
  have test : Fixed F (fun x : Stripping F × ℕ => x.1.1.virtual x.2) :=
    a.fst.fst.snd.fst.snd.snd.fst.get a.snd
  apply Paid.split b (test.paid x b)
  · let J := {i // (x i).1.1.virtual (x i).2 = true}
    have h := d.payScan blank_cost f (fun j : J => x j) (fun j => b j)
      (fun j => (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (l j j.property))
    exact h.congr (fun i => (ite_eq_left i.property).symm)
  exact ((z.paid x b).pull Subtype.val).congr (fun i => (ite_eq_right i.property).symm)

theorem pay_strip (x : I → Stripping F) (d : I → ℕ)
    (b : Budget T₀)
    (l : ∀ i, ∀ j < (x i).1.1.1.1, (x i).1.virtual j = true →
      ((x i).2.2 j).2.1 ≤ d i)
    (h : ∀ i, ((x i).1.1.1.1:ℝ) * ((d i+1:ℕ):ℝ) ≤ T₀ i) :
    Paid F x (fun i => (x i).1.strip (x i).2) T₀ := by
  let U := fun i => ((d i+1:ℕ):ℝ)
  have g : Budget U := Budget.of_nat (by intro i;omega)
  have a := Paid.input (F:=F) (a:=x) (T:=T₀)
  apply a.snd.fst.pair
  apply Paid.tabulate (n:=fun i => (x i).1.1.1.1)
    (f:=fun i => (x i).1.stripAt (x i).2)
    b g 1 (by simpa [U] using h) a.fst.fst.fst.fst (blank_cost.paid x b)
  exact pay_strip_at _ (fun j => g j.1) (fun i p => Nat.cast_le.mpr
    ((l i.1 i.2.val i.2.isLt p).trans (Nat.le_succ _)))

end Stock
end

end NR53.Branched.Rescan.Period
