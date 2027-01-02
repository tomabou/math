import NR15.Root.Strung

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

theorem sole (r : Stars K owner) (p : Saturated K owner f)
    (u : UnitStar owner j₀ univ) (d : f j₀ = 0) {k m : I} (v : k ≠ j₀) (q : m ≠ j₀) :
    k = m := by
  have z (i : I) (h : i ≠ j₀) : ∃ t : F, axis F i = t • f := by
    apply p
    intro X a l
    obtain ⟨j,y,b,e⟩ := u.subset a (by simpa using l)
    rw [inter_univ] at e
    have t := (u.2 j).mp y
    rw [e,pair_hit r.form (r.inside j₀ j (u.1.trans t.symm)) b.symm,Flag.det]
    simp [axis,d,h,h.symm]
  obtain ⟨t,e⟩ := z k v
  obtain ⟨u,g⟩ := z m q
  have a : 1 = t * f k := by simpa [axis] using congrFun e k
  have b : 1 = u * f m := by simpa [axis] using congrFun g m
  by_contra d
  have c : 0 = t * f m := by simpa [axis,d,Ne.symm d] using congrFun e m
  rcases mul_eq_zero.mp c.symm with x|x
  · simp [x] at a
  simp [x] at b

/-- Which outgoing rows of earlier blocks can be observed in the normal part. -/
structure Scanned (w : Rack I F) (K : Matrix I I F) (f : I → F)
    (a : ℕ) (L : PathList I F) : Prop where
  small : 2 ≤ a
  localize : ∀ j ∈ w.via, j < a → ∃ k ∈ w.X K f, k < a ∧
    w.driver K f 0 k = w.driver K f 0 j
  available : ∀ e ∈ L, ∃ k ∈ w.X K f, k < a ∧ w.driver K f 0 k = e.2

theorem start (w : Rack I F) (K : Matrix I I F) (f : I → F) : Scanned w K f 2 [] :=
  ⟨le_rfl,fun _ m y => (y.not_ge (mem_Ico.mp m).1).elim,by simp⟩

variable (u₀ : Scanned w K f a H)
include u₀

theorem Scanned.visible (q : w.first i = a) (n : i ∈ w.named K f) :
    Present (Symbol.normal (w.X K f)) (w.baseRow K f i) := by
  obtain ⟨j,_,m⟩ := (mem_filter.mp n).2
  rcases Rack.support m with rfl | ⟨t,d⟩
  · exact ⟨_,mem_insert_self ..,m⟩
  rw [q] at d
  obtain ⟨k,p,b,e⟩ := u₀.localize _ t d
  refine ⟨k,mem_insert_of_mem p,?_⟩
  rw [Rack.row (g:=0) (mem_inter.mp p).1 (q.symm ▸ b),e]
  rwa [Rack.row (g:=0) t (q.symm ▸ d)] at m

theorem Scanned.direct (z : Seen H f g) :
    ∃ y, y ⬝ᵥ g ≠ 0 ∧ ∀ i ∈ w.pegs, w.first i = a → y ⬝ᵥ w.vec i ≠ 0 → i ∈ w.named K f := by
  rcases seen_last.mp z with t|⟨U,v,V,rfl,_,t⟩
  · exact ⟨f,t,fun _ m _ d => Rack.ordinary (j:=0) m (by rwa [Rack.zero])⟩
  obtain ⟨j,p,l,z⟩ := u₀.available _ (by simp : v ∈ U ++ v :: V)
  refine ⟨v.2,t,fun i m q d => Rack.ordinary (j:=j) m ?_⟩
  rwa [Rack.row (g:=0) (mem_inter.mp p).1 (q.symm ▸ l),z]

include b₀ s

theorem Scanned.coordinate (u : OpenAt H f M₁)
    (p : Group K owner T M₁ (traces K (Z.map Prod.fst)))
    (m : t ∈ Z) :
    ∃ k ∈ w.X K f, k < b ∧ w.driver K f 0 k = w.driver K f 0 t.2 := by
  obtain ⟨x,c,q⟩ := u
  obtain ⟨y,l,d⟩ := u₀.direct q
  obtain ⟨_,mn,e,r⟩ := p.copy _ _ c l _ (b₀.trace m)
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp mn
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp j
  have h := b₀.transit k
  have g : y ⬝ᵥ w.vec v.2 ≠ 0 := by rw [b₀.vector _ k]; exact r
  exact ⟨v.2,mem_inter.mpr ⟨h,d _ (s.inside h) (b₀.first _ k) g⟩,
    (mem_Ico.mp (b₀.index k)).2,by rw [b₀.row k,b₀.row ‹t ∈ Z›]; exact e⟩

end NR15.Root.Booth
