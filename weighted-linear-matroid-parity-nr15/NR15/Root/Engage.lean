import NR15.Root.ModelCounts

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

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

open NR15.Root.Flag
variable {J J₁ J₂ : Net.Plan}

variable {a₀' a₁' a₂' : Archive F} {history : Mem Receipt} {order : Mem (ℕ × ℕ)}

variable {τ : Schema}

variable {s : Intervals}

open DNS.RangeCheck
variable {ids : DNS.Stack} {bp : Mem (Blank F)}

variable {units₀ : Installed F} {pos : Mem ℕ}

def rack (h : ℕ) (σ : Schema) (l n : ℕ) (u : Mem ℕ) (ids : DNS.Stack)
    (s : Installed F) : Bench F := (((h,l,σ),n,u),ids,s)

theorem Current.bench (p : Current X D σ x α x.lead units₀)
    (a : Issued X D x) (m : DNS.Stack.Lists ids x.lead)
    (v : ∀ i ∈ x.named, seed pos i = x.link i)
    (g : ∃ y, Grades X σ x.cols y) (l : Layout X D h α σ) :
    Stocked X D σ h α x (Index.bench (rack h σ (ceiling X) x.free pos ids units₀)) := by
  have t (i) (q : i ∈ x.named) := p _ (a.good.2.self_mem q)
  refine ⟨rfl,rfl,fun d => ?_,a.good.1.via,fun i m _ => ?_,fun i m => ?_,
    fun i m => ?_,fun i m h => ?_,g⟩
  · cases d <;> exact model_size m p _
  · rw [← a.copies i m]
    exact (t _ m).1.hot l
  · simp only [units,Index.bench,aliases,rack,tab_in _ _ (a.good.1.early _ m),v _ m]
    exact (t _ m).2.2.trans (copy_color a m)
  · simp only [tagsOf,Index.bench,originTags,rack,tab_in _ _ (a.good.1.early _ m)]
    exact (a.origin _ m).symm
  simp only [units,linksOf,Index.bench,aliases,preds,rack,
    tab_in _ _ (a.good.1.early _ m),v _ m]
  rw [← a.copies _ m]
  exact ⟨(t _ m).1,(t _ m).2.1⟩

def benchSize (p : Bench F) := p.1.2.1 + p.2.1.1

theorem model_quick (u : Bool) :
    Quick F benchSize (fun p : Bench F => howMany p u) := by
  let f := fun z : (Bench F × ℕ) × ℕ =>
    let i := z.1.1.2.1.2 z.1.2
    if i < z.1.1.1.1.2.1 then
      if ink (z.1.1.2.2.1 i) = u then z.2+1 else z.2 else z.2
  exact DNS.payScan (a:=fun p : Bench F => p) (n:=fun z => z.2.1.1) (s:=fun _ => 0)
    (by circuit) (by circuit) (show Fixed F f by unfold f; circuit)
    (Quick.unit (benchSize (F:=F))) (fun i => le_trans (by exact_mod_cast Nat.le_add_left i.2.1.1 i.1.2.1)
      (le_add_of_nonneg_right zero_le_one))

theorem bench_quick :
    Quick F benchSize (bench (F:=F)) := by
  let q := fun p : Bench F => p.1.2.1
  have f := Fixed.var (F:=F) (X:=Bench F)
  have a : Quick F q aliases := tabQuick f.fst.snd.fst
    (show Fixed F (fun _ : Bench F => device false 0 0 (0:F) (fun _ => 0)) by circuit)
    (show Fixed F (fun z : Bench F × ℕ => z.1.2.2.1 (seed z.1.1.2.2 z.2)) by circuit)
  have b : Quick F q preds := tabQuick f.fst.snd.fst
    (show Fixed F (fun _ : Bench F => (0:ℕ)) by circuit)
    (show Fixed F (fun z : Bench F × ℕ => z.1.2.2.2 (seed z.1.1.2.2 z.2)) by circuit)
  have c : Quick F q (fun p => originTags F p.1.2.1) := tabQuick f.fst.snd.fst
    (show Fixed F (fun _ : Bench F => ((0:ℕ),(0:ℕ),(0:F))) by circuit)
    (show Fixed F (fun z : Bench F × ℕ => Flag.Symbol.direct F z.2) by circuit)
  have u : Quick F benchSize (fun p : Bench F =>
      (p.1.1,(p.1.2.1,howMany p true,howMany p false))) :=
    (Quick.fixed _ f.fst.fst).pair ((Quick.fixed _ f.fst.snd.fst).pair
      ((model_quick true).pair (model_quick false)))
  have l : ∀ p : Bench F, (q p:ℝ)+1 ≤ benchSize p + (1:ℝ) :=
    fun p => add_le_add_left (by exact_mod_cast Nat.le_add_right _ _) _
  exact u.fst.pair (u.snd.pair ((a.mono l).pair ((b.mono l).pair (c.mono l))))

def engage (F : Type) [Field F] [DecidableEq F] :=
  Job.fast (F:=F) benchSize (bench (F:=F)) bench_quick

end NR15.Root.Index
