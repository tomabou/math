import NR15.Tier.QnThin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}
variable {κ₁ : Archive F I} {ρ : I → I} {α : Upper I} {π₀ : I → ℤ}


theorem zero_count (e : Chose Δ L B 1) (g : B 1 = 1) : (marks L Δ).card = 0 := by
  obtain ⟨Z,n,d,v⟩ := e
  have l := term_order (F:=F) n List.nodup_nil
    (show term F Z.reverse = term F ([].reverse : List I) from
      B.injective (v.symm.trans g.symm))
  exact (marked d n).trans l.length_eq

theorem voidRated (κ : Archive F I) (π₀ p : I → ℤ) (m : ℕ) :
    Rated κ π₀ m m ∅ p (LinearEquiv.refl _ _) (neutral F I) := by
  intro κ₁ β Δ c θ g z u w b x y a h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := a
  rw [zero_count h rfl,Cost,Ico_self,sum_empty]
  exact Record.unit ..

theorem leafRated (κ : Archive F I) (π₀ p s : I → ℤ) (m : ℕ) (L : Set I) (j : I) :
    Rated κ π₀ m m L p (LinearEquiv.refl _ _) (leaf F p s j L) := by
  intro κ₁ β Δ c θ g z u w b x y a h
  rw [Cost,Ico_self,sum_empty]
  rcases a with ⟨rfl,rfl,rfl,rfl⟩ | ⟨i,_,e,rfl,rfl,rfl,rfl⟩
  · rw [zero_count h rfl]
    exact Record.unit ..
  obtain ⟨Z,n,d,v⟩ := h
  have f : Z.Perm [j,i] := by
    apply term_order (F:=F) n (by simp [Ne.symm e])
    change _ = basisElt F i * (basisElt F j * 1)
    rw [mul_one]
    exact v.symm
  rw [marked d n,f.length_eq]
  have a := Record.init (F:=F) p β θ [i,j] (by exact ⟨1,rfl⟩)
  simpa [weight,term,word] using a

theorem exactly (u : Upper.Build r α ρ π p s P B) (d : P w b x y)
    (q : Chose Δ α.zone B x)
    (a : ∀ i ∈ α.zone, π₀ i = π i) :
    ∃ Z, Z.Nodup ∧ Exactly Δ α.zone Z ∧ weight π₀ Z = w := by
  obtain ⟨X,g,t,_,h⟩ := (u.reads w b x).mp ⟨y,d⟩
  obtain ⟨Y,n,z,e⟩ := q
  have m := u.distinct g
  have f := term_order (F:=F) m n (B.injective (h.symm.trans e))
  exact ⟨X,m,fun i => f.mem_iff.trans (z i),
    (Rule.reweight X π₀ π (fun i e => a i (g.belongs i e))).trans t⟩

theorem Rated.lift (e : Rated κ π₀ m t α.zone p B Q) (i : Sub Q P)
    (u : Upper.Build r α ρ π p s P B)
    (ag : ∀ i ∈ α.zone, π₀ i = π i)
    (a : κ.Span m t α.zone) (r : m ≤ t) (h : v j = 1)
    (k : κ.Known t α.zone π p s l j v (B.trans (liftAt A j v h)))
    (z : Allowed p s j v) (f : Legal p s A) (odd : ∀ i, s i % 2 = 1)
    (pos : 0 < l)
    (y₀ : Realizes (stretch p j l) s (installed P p A j v) (stars F j α.zone)) :
    Rated κ π₀ m (t+1) α.zone (stretch p j l) (B.trans (liftAt A j v h))
      (trim (installed Q p A j v)) := by
  intro κ₁ β Δ c θ g b q w d x y val chosen
  have rep := (y₀.bound ((i.install p A j v).sub val.1)).1
  rcases val with ⟨⟨x,y,h₀,rfl,rfl⟩,live⟩
  have o := chosen.child
  obtain ⟨X,n,ex,price⟩ := exactly u (i.sub h₀) o ag
  have w₀ := e g b (parent g a k c) h₀ o
  rw [Cost,←sum_Ico_consecutive _ r (Nat.le_succ _),Nat.Ico_succ_singleton,sum_singleton]
  refine w₀.rise h z f odd pos rep ?_ (off g k b) (fun _ => q.upper r k g n ex price)
  intro ne
  rcases live with p | a₀
  · rw [p] at chosen
    refine (ne ?_).elim
    apply zero_count chosen
    rw [LinearEquiv.trans_apply,u.confined.one]
    change Spin.single j v A 1 = 1
    rw [Spin.single,A.one,map_one]
  exact a₀

end NR15.Tier.Track
