import NR15.Root.Floored

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Booth
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

variable (s : Framed w) (v₀ : Spotted w K f) (p₀ : Painted w K f χ price a)

variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)}
open DNS.Spine

variable (b₀ : Stretch w a b Z)

variable {j₀ k₀ : I} {l₀ : Section I F} {U₁ : List I}
  (s₁ : Stars K owner) (fill : Saturated K owner f)

variable (y : Parade w K owner ρ a T J W)
    (u₀ : Scanned w K f a H) (d₀ : Front K owner ρ S T Y₁ Y₀ H)

include s₁

theorem companion (m : j₀ ∈ T) (l : DNS.AllOrNone owner T) :
    ∃ k ∈ T, k ≠ j₀ := by
  by_cases p : owner j₀ = j₀
  · obtain ⟨k,d,e⟩ := s₁.arms j₀
    exact ⟨k,l _ m _ d,p ▸ e⟩
  exact ⟨owner j₀,l _ m _ (s₁.idem _),p⟩

theorem arms_live (m : Arms owner ρ T j₀ U₁) : ∃ k, k ∈ U₁ := by
  obtain ⟨k,u,v⟩ := companion s₁ m.star.mem m.closed
  exact ⟨k,(m.all k).mpr ⟨u,v⟩⟩

theorem entire {c : I → F} (u : Section.Cert K owner (.first T j₀ c))
    (v : Normal K owner T c ρ Y) (m : Lost g Y) (p : g ⬝ᵥ axis F j₀ = 0)
    (q : k₀ ∈ T) : g k₀ = 0 := by
  have z := u.2.2 g ((v.complete s₁).mp m) _ (u.2.1.correction (on_axis q))
  simpa [dotProduct_sub,dotProduct_smul,p] using z

theorem full_live {c : I → F} (u : Section.Cert K owner (.first T j₀ c))
    (v : Normal K owner T c ρ Y) : ∃ k, k ∈ Y := by
  obtain ⟨k,d,t⟩ := companion s₁ u.atPin u.closed
  by_contra! z
  change k ≠ j₀ at t
  have p := entire s₁ u v (g:=axis F k) (fun a m => (z a m).elim)
    (by simp [axis,t,t.symm]) d
  simp [axis] at p

theorem all_live (d : l₀.Cert K owner) (b : Bundle K owner ρ l₀ Q₁ B) :
    ∃ t, t ∈ B := by
  cases l₀ with
  | first =>
    obtain ⟨Y,t,_,rfl⟩ := b
    obtain ⟨x,m⟩ := full_live s₁ d t
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩⟩
  | second =>
    obtain ⟨U,r,_,rfl⟩ := b
    obtain ⟨x,m⟩ := arms_live s₁ r
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩⟩

theorem entire_bundle (d : l₀.Cert K owner) (b : Bundle K owner ρ l₀ Q₁ B)
    (z : ∀ u ∈ B, g ⬝ᵥ u.1.1 = 0 ∧ g ⬝ᵥ u.1.2 = 0) (m : k₀ ∈ l₀.axes) : g k₀ = 0 := by
  cases l₀ with
  | first T j c =>
    obtain ⟨Y,t,_,rfl⟩ := b
    obtain ⟨x,v⟩ := full_live s₁ d t
    exact entire s₁ d t (fun a e => (z _ (List.mem_map.mpr ⟨_,e,rfl⟩)).1)
      (z _ (List.mem_map.mpr ⟨_,v,rfl⟩)).2 m
  | second T j =>
    obtain ⟨U,r,_,rfl⟩ := b
    obtain ⟨x,v⟩ := arms_live s₁ r
    by_cases e : k₀ = j
    · subst j
      exact (dot_axis _ _).symm.trans (z _ (List.mem_map.mpr ⟨_,v,rfl⟩)).1
    exact (dot_axis _ _).symm.trans (z _ (List.mem_map.mpr ⟨_,(r.all _).mpr ⟨m,e⟩,rfl⟩)).2

end NR15.Root.Booth
