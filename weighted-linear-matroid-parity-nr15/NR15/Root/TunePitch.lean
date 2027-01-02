import NR15.Root.Tune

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

theorem Hot.trim (e : Hot X D σ (x.cols (x.link i))) (j : ℕ) :
    Hot X D σ (hi X x i j) :=
  fun d _ s w => e d _ s (fun h => w (by simp [hi,Flag.Symbol.trim,DP.skip,h]))

theorem Hot.residue (p : Hot X D σ (x.cols (x.link i)))
    (q : Hot X D σ (lo x j)) (ρ : F) :
    Hot X D σ (residue X x i j ρ) := by
  intro d k m t
  by_contra l
  have a : hi X x i j k = 0 := by_contra (fun h => l (p.trim j d _ m h))
  have b : lo x j k = 0 := by_contra (fun h => l (q d _ m h))
  exact t (by simp [Sheet.residue,a,b])


variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

theorem Fit.expand (w : Includes α β) : Fit X D σ h β x r₀ i j P Q :=
  {p₀ with stock := p₀.stock.expand w,frame := p₀.frame.expand w}

theorem Fit.pitch (r : Room N X D x.live x.link h α f c) (e : X ⊆ N) :
    ∃ k g n d, (tone F).Runs (request r₀ f x i j) (g,scored X x i j k) n ∧
      Room N X D x.live x.link h α g d ∧ PairPeak X (hi X x i j) (lo x j) k ∧
      n + charge h d ≤ rate h σ + charge h c := by
  obtain ⟨g,y,n,d,w,r',u,a⟩ := r.query e p₀.image₁ p₀.frame false (x.link j) (width σ)
  rw [support_normal] at u
  have t : Parent X (hi X x i j) y := by
    apply p₀.high_short.parent
    unfold hi trim cell
    rw [p₀.appeal.rightmost.fixed]
    exact u
  have v := (p₀.stock.data _ p₀.appeal.early p₀.right.2).2
  have q := double_peak t v p₀.appeal.lo_live
  let k := max y (linksOf r₀ (x.link j))
  have z : Index.pitch (request r₀ f x i j) =
      ((h,false,x.link j,width σ),σ,f,units r₀ (x.link i)) := by
    simp [Index.pitch,request,p₀.stock.chart,p₀.stock.height,hiDev]
  refine ⟨k,g,n,d,⟨(request r₀ f x i j,g,y),⟨rfl,by rw [z]; exact w⟩,
    ⟨?_,(query F).pos w⟩⟩,r',q,a⟩
  change (g,scored X x i j k) = (g,seek (request r₀ f x i j) k)
  obtain ⟨a₁,a₂⟩ := p₀.values (f:=f) q
  change high _ k = _ at a₁
  change low _ k = _ at a₂
  rw [seek,a₁,a₂]; rfl

theorem Fit.agree (m : l ∈ D) :
    high (request r₀ f x i j) l = hi X x i j l ∧
      low (request r₀ f x i j) l = lo x j l := by
  have e : l ∉ cell X x.link (x.link j) :=
    fun w => disjoint_left.mp p₀.disj (mem_cell.mp w).1 m
  unfold low high request loDev hiDev
  simp only [p₀.stock.chart,hi,outside e]
  exact ⟨p₀.image₁.applies true _ m,p₀.image₂.applies true _ m⟩

end NR15.Root.Index
