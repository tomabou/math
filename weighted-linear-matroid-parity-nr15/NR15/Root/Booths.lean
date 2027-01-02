import NR15.Root.Seating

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

variable (total : Parade w K owner ρ 2 univ J W)
    (floor₀ : Floored w) (upper : (w.pegs.image w.root).card ≤ Fintype.card I)
    (pin : ∃ q, End univ f q)
    {o : Mem ℕ} {Z₀ : Net.Deck I F}

theorem range_two : range 2 = ({0,1} : Finset ℕ) := by
  ext i
  simp only [mem_range,mem_insert,mem_singleton]
  omega

include s s₁ fill total floor₀ p₀
theorem Parade.canvas :
    Canvas (w.R K f) (w.V K f) (w.X K f) (w.D K f) (w.sheet K f) w.vec :=
  s.canvas (total.spotted s s₁ fill floor₀) p₀

theorem Parade.prepared :
    Prepared K f W (w.sheet K f) (w.R K f) (w.V K f) (w.X K f) (w.D K f) w.vec w.label J := by
  have h := total.canvas s p₀ s₁ fill floor₀
  refine ⟨h.issued,total.named s f,h.native,h.backdrop,s.fst,s.snd,fun g =>
    ⟨w.driver K f g,Rack.source,Rack.probe,?_⟩⟩
  rw [← range_two]
  exact total.schedule s s₁ f g

include upper pin

theorem Parade.program
    (heavy : Forested owner G)
    (common : G.Nonempty → p ∈ w.named K f ∧ p < ceiling (w.X K f))
    (slot : ∀ k ∈ G, SeatOf K owner f ρ G (w.R K f) (w.V K f) (w.X K f)
      (w.D K f) w.vec w.label (w.sheet K f) p J k (o (e k)))
    (inj : Set.InjOn (o ∘ e) G) :
    Programmed K owner f ρ G e o (w.R K f) (w.V K f) (w.X K f) (w.D K f)
      w.vec w.label (w.sheet K f) p J W χ := by
  have t := total.prepared s p₀ s₁ fill floor₀
  exact ⟨⟨⟨total.canvas s p₀ s₁ fill floor₀,total.full s s₁,
    total.capacity s s₁ fill floor₀ upper⟩,t.named,common,slot,inj⟩,t,
    total.suite s₁,total.blocked,total.nonempty s s₁ pin,s₁,fill,pin,heavy,
    fun _ _ m => congrArg Prod.fst (p₀.grade _ _ m)⟩

theorem Parade.ordinary (e : I → ℕ) (o : Mem ℕ) :
    Programmed K owner f ρ ∅ e o (w.R K f) (w.V K f) (w.X K f) (w.D K f)
      w.vec w.label (w.sheet K f) 0 J W χ :=
  total.program s p₀ s₁ fill floor₀ upper pin
    (by simp [Forested]) (by simp) (by simp) (by simp [Set.InjOn])

end NR15.Root.Booth
