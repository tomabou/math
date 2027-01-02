import NR15.Root.PlayLoud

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

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

variable {P₁ P₂ : Finset ℕ} {b₁ : Books}


abbrev Desk (F : Type) := (Tune F × ToneData F) × DNS.Book × Plot F
abbrev Played (F : Type) := (Vault × Plot F) × DNS.Book

def announce (a : Desk F × Books) :=
  let r := a.1.1.1.1
  let t := a.1.1.1.2
  ((speaker r t.2.1 t.2.2 a.1.1.2 a.2,(t.1,a.1.2.2),true),free r+1)

def perform (F : Type) [Field F] [DecidableEq F] : Job F (Desk F) (Played F) :=
  ((readBoth F).along (fun a => supports a.1.2 a.1.1.1 a.1.1.2.2.2 a.2.1) (by circuit)).seq <|
    ((alarm F).along announce (by circuit)).seq <|
      Job.step (fun z => (z.2,z.1.2.1)) (by circuit)

def desk (X : Finset ℕ) (x : Sheet F) (i j k : ℕ) (y : Device F) (l : ℕ)
    (r : Stock F) (f : Vault) (m : DNS.Book) (p : Plot F) : Desk F :=
  ((request r f x i j,proto X x i j k y l),m,p)

variable (j₀ : Judgment X D σ h α x r₀ i j P Q k y l)
include j₀

theorem Judgment.sweep (r : X ⊆ N) (q : Room N X D x.live x.link h α f c)
    (a : LiveSet X x i j k y l r₀ mark b₁ h σ)
    (p : Plays X D σ h α (hears X x i j k y l r₀ b₁) pred out x.live S)
    (s : Sweep F pred out x.live Z L) (u₀ : Plot F) :
    ∃ g u₁ n b, (perform F).Runs (desk X x i j k y l r₀ f mark u₀) ((g,u₁),b₁.1) n ∧
      More u₀ u₁ (raises S L) ∧ Room N X D Z x.link h α g b ∧
      n + charge h b ≤ 4 * rate h σ * (L.length + 1) + charge h c := by
  have v : x.live.card ≤ free r₀ := by
    rw [j₀.start.stock.free]
    exact (card_le_card (show x.live ⊆ range x.free from
      fun _ m => mem_range.mpr (j₀.start.appeal.good.1.separate _ m).2.1)).trans_eq (card_range _)
  obtain ⟨g,u₁,t,b,o,w,r',e⟩ := p.execute r q s u₀ v
  refine ⟨g,u₁,rate h σ+t,b,
    ⟨(_,b₁),⟨rfl,(readBoth F).mono a (by omega)⟩,
      (_,(g,u₁)),⟨rfl,(alarm F).mono o (by omega)⟩,
      ⟨rfl,by have := rate_pos h σ; omega⟩⟩,w,r',?_⟩
  nlinarith

theorem Judgment.leaf (r : X ⊆ N) (q : Room N X D x.live x.link h α f c)
    (m : DNS.Book.Good mark S) (s : Silent X x.cols (lo x j) (residue X x i j ρ)
      (x.tag i j ρ) x.live Z L) (u₀ : Plot F) :
    ∃ g u₁ w n b, (perform F).Runs (desk X x i j k y l r₀ f mark u₀) ((g,u₁),w) n ∧
      More u₀ (record u₁ (x.tag i j ρ) w) (raises S L) ∧
      Room N X D Z x.link h α g b ∧
      n + charge h b ≤ 4 * rate h σ * (L.length + 1) + charge h c := by
  obtain ⟨P₁,E,d,e,rfl⟩ := s.log
  obtain ⟨b₁,a,v,t⟩ := j₀.quietPlay m (j₀.silent s) s.zero d
  obtain ⟨g,b,n,u,w,l',r',q'⟩ := j₀.sweep r q a v e u₀
  refine ⟨_,_,_,_,_,w,?_,r',?_⟩
  · rw [raises_append]; exact l'.append (write_one _ _ t)
  simp only [List.length_append,List.length_singleton]
  nlinarith

end NR15.Root.Index
