import NR15.Parity.Join

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Parity

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}

open NR15.Height
variable {c₁ c₂ : I → I} {f : (I → F) →ₗ[F] (I → F)}
variable {T U : List I}




open scoped Classical
theorem uniform (h : Even X.length) (r : ∀ i ∈ X, ∀ j ∈ X, c₁ i = c₁ j) :
    Same c₁ X [] := by
  intro s d
  obtain ⟨a,t⟩ := h
  by_cases y : X = []
  · rw [y]
  obtain ⟨i,l⟩ := List.exists_mem_of_ne_nil X y
  rw [Rule.reweight X s (fun _ => s i) (fun j b => d j i (r j b i l))]
  have v : weight (fun _ => s i) X = X.length * s i := by
    clear d r t l y
    induction X with
    | nil => simp [weight]
    | cons j X ih => rw [weight_cons,ih,List.length_cons,Nat.cast_succ];ring
  rw [v,t,Nat.cast_add,add_mul]
  change _ = (0:ℤ) % 2
  omega

theorem undisc (p : I → ℤ) (X : List I) : Height.bill none p X = 5*weight p X := by
  have z : weight (fun i => Height.level none (p i)) X = 0 := by
    induction X with
    | nil => rfl
    | cons i X ih => rw [weight_cons,Height.level,zero_add];exact ih
  unfold Height.bill saving
  rw [z,ite_self,sub_zero]

theorem block (h : Space none p w x) (r : ∀ i ∈ L, ∀ j ∈ L, c₁ i = c₁ j) :
    Span c₁ p w [] (push (mask F L) x) := by
  induction h with
  | zero => rw [map_zero];exact .zero
  | add _ _ a b => rw [map_add];exact a.add b
  | scale c _ a => rw [map_smul];exact a.scale c
  | term' X m g b =>
    rw [cut_word]
    split
    · rename_i e
      rw [undisc] at b
      exact .atom X m (uniform g (fun i a j d => r i (e i a) j (e j d))) b
    · exact .zero

theorem Span.revise (h : Span c₁ p w [] x) (r : ∀ i ∈ L, p i = q i) :
    Span c₁ q w [] (push (mask F L) x) := by
  induction h with
  | zero => rw [map_zero];exact .zero
  | add _ _ a b => rw [map_add];exact a.add b
  | scale c _ a => rw [map_smul];exact a.scale c
  | atom X m g b =>
    rw [cut_word]
    split
    · rename_i e
      rw [Rule.reweight X p q (fun i d => r i (e i d))] at b
      exact .atom X m g b
    · exact .zero

structure Ready (c : I → I) (α : Structure I) (π p ρ : I → ℤ) (B : Op)
    (X : List I) (w : ℤ) (x : D) : Prop where
  basic : Preserved none α π p ρ B X w x
  even : Span c p (budget π X w) [] x

theorem batch (h : Preserved none α π p ρ B X w x)
    (a : ∀ i ∈ α.zone, ∀ j ∈ α.zone, c₁ i = c₁ j) :
    Ready c₁ α π p ρ B X w x := by
  refine ⟨h,?_⟩
  simpa only [h.place.masked] using block h.bound a



theorem revise {π' : I → ℤ} (h : Ready c₁ α π p ρ B X w x) (g : Pick α X)
    (a : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i) : Ready c₁ α π' q ρ B X w x := by
  refine ⟨adjust h.basic g a,?_⟩
  have u := h.even.revise (q:=q) (fun i v => (a i v).2)
  rwa [h.basic.place.masked,budget,Rule.reweight _ π π' (fun i t => (a i (g.belongs i t)).1)] at u

theorem combine (f : Ready c₁ α π p ρ B X w x) (g : Ready c₁ β π p ρ E Y u y)
    (a : Confined B α.zone) (b : Confined E β.zone)
    (d : Disjoint α.zone β.zone) (c : Pick α X) (e : Pick β Y) :
    Ready c₁ (.merge α β) π p ρ (B.trans E) (X++Y) (w+u) (x*y) := by
  refine ⟨Height.both f.basic g.basic a b d c e,?_⟩
  by_cases h : X = []
  · obtain ⟨rfl,rfl⟩ := f.basic.idle h
    rw [one_mul,zero_add,h,List.nil_append];exact g.even
  by_cases k : Y = []
  · obtain ⟨rfl,rfl⟩ := g.basic.idle k
    rw [mul_one,add_zero,k,List.append_nil];exact f.even
  rw [← fork h k]
  exact (f.even.join g.even).raise (by omega) (Same.rfl c₁ [])

theorem grove (e : Kept κ.Known b₀ m α π p s P B) (o : ∀ i, s i % 2 = 1)
    (a : Pick α X) (v : Chosen κ cut α X) (b : Blank α H) (d : Height.Safe α B H ρ)
    (z₀ : ∀ i j, α.together i j → c₁ i = c₁ j) :
    ∃ x, Ready c₁ α π p ρ B X (score (beginAt κ) cut α m none) x := by
  induction e generalizing X H with
  | void =>
    cases a
    refine ⟨_,Height.unit _ _ _ _ (confined_id _ _),?_⟩
    exact Span.single F (Same.rfl c₁ []) (p:=_) (by simp [budget,excess,weight,score])
  | pair _ q _ =>
    exact ⟨_,batch (Height.pair a q _ _) (fun i x j y => z₀ _ _ ⟨x,y⟩)⟩
  | merge h k z ih ik =>
    cases a with
    | both f g =>
      have x := h.clean.built.confined
      have y := k.clean.built.confined
      obtain ⟨x',u⟩ := ih o f (v.left z g)
        (fun i j w => b i j (.inl w)) (d.left x y z) (fun i j l => z₀ i j (.inl l))
      obtain ⟨y',w⟩ := ik o g (v.right z f)
        (fun i j w => b i j (.inr w)) (d.right x y z) (fun i j l => z₀ i j (.inr l))
      exact ⟨_,combine u w x y z f g⟩
  | @raise n α π p s P B l j v₀ r A h pos held allow legal off cross small ran all entry _ =>
    obtain ⟨x,u⟩ := Height.forest (.raise (h:=r) h pos held allow legal off cross small ran all entry)
      o a v b d none
    exact ⟨x,batch u (fun i x j y => z₀ _ _ ⟨x,y⟩)⟩
  | adjust _ odd eq ih =>
    obtain ⟨x,u⟩ := ih odd a v b d z₀
    exact ⟨x,revise u a (fun i r => ⟨(eq i r).1,(eq i r).2.1⟩)⟩


end NR15.Parity
