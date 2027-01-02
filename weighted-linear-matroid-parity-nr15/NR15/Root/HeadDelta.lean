import NR15.Root.TunePitch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

theorem self_image (p : Private X D α σ y) (l : cut y ≤ width σ) :
    Image X D α σ (get σ y) y :=
  ⟨l,p,by simp [get],fun _ _ _ => rfl⟩

theorem Image.truncated (e : Image X D α σ a₀ y) (k : ℕ) :
    Image X D α σ (get σ (truncate y k)) (truncate y k) :=
  self_image e.ready ((min_le_right k _).trans e.cut)

theorem Image.hot (q : Image X D α σ a₀ y) (t : Layout X D h α σ) : Hot X D σ a₀ :=
  fun _ _ m e => (q.members t m e).trans_le q.cut

theorem Parent.eqOn (e : Parent X a₀ i) (q : ∀ j ∈ X, a₀ j = b₀ j) :
    Parent X b₀ i := by
  refine ⟨fun t => ⟨(e.1 t).1,?_⟩,fun j m v => ?_⟩
  · rw [← q _ (e.1 t).1]; exact (e.1 t).2
  rw [← q _ m]; exact e.2 _ m v

theorem Room.parent (r : Room N X D x.live x.link h α f c) (p : X ⊆ N)
    (g : Good X x) (t : Layout X D h α σ) (a : Image X D α σ a₀ y) :
    ∃ z i k b, (Index.query F).Runs ((h,false,width σ,width σ),σ,f,y) (z,i) k ∧
      Room N X D x.live x.link h α z b ∧ Parent X a₀ i ∧
      k + charge h b ≤ rate h σ + charge h c := by
  obtain ⟨z,i,k,b,u,r',v,e⟩ := r.query p a t false (width σ) (width σ)
  have m := (a.hot t).normal
  have q : support X D x.live x.link false (width σ) a₀ = contacts X a₀ := by
    ext j
    simp only [support,contacts,mem_filter,available,Bool.false_eq_true,ite_false]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,
      fun h => ⟨h.1,((g.all j).trans_lt (m j h.1 h.2)).ne,h.2⟩⟩
  rw [q] at v
  exact ⟨_,_,_,_,u,r',m.parent v,e⟩

theorem Blended.cut_lt (b : Blended X D α σ y₁ y₂ ρ y) (a : Index.cut y₁ ≤ width σ) :
    Index.cut y ≤ width σ := b.cut.trans_le ((limit_le ..).trans a)

variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

theorem Fit.colored (p : PairPeak X (hi X x i j) (lo x j) k)
    (e : hi X x i j k / lo x j k ≠ 0) :
    ink (units r₀ (x.link i)) = ink (units r₀ (x.link j)) := by
  have m : lo x j k ≠ 0 := fun h => e (by simp [h])
  rw [p₀.stock.color _ p₀.appeal.late,p₀.stock.color _ p₀.appeal.early]
  exact p₀.appeal.match_ _ p.row m (div_mul_cancel₀ _ m).symm e

theorem Fit.truncated (b : Blended X D α σ (units r₀ (x.link i))
    (units r₀ (x.link j)) ρ y)
    (p : PairPeak X (hi X x i j) (lo x j) k)
    (a : lo x j k ≠ 0) (q : hi X x i j k = ρ * lo x j k) :
    ρ ≠ 0 → k = 0 ∨ k < cut y := by
  intro e₀
  by_cases m : k = 0
  · exact .inl m
  right
  have u := (mem_insert.mp p.row).resolve_left m
  rw [b.cut,Index.limit]
  split
  next e =>
    exact False.elim (e₀ e)
  next e =>
    have v : x.cols (x.link i) k ≠ 0 := fun r => (mul_ne_zero e a)
      (q.symm.trans (by simp [hi,trim,DP.skip,r]))
    exact lt_min (p₀.image₁.members (δ:=false) p₀.frame u v)
      (p₀.image₂.members (δ:=false) p₀.frame u a)

end NR15.Root.Index
