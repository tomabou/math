import NR15.Root.ArmSeat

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

variable (wnd : Watch w K owner ρ f a (U ∪ T) Z₀ H)
    (stall : Stall w K owner ρ a b (.second U j₀) Q₁ Z)
    (proper : U = univ → f j₀ ≠ 0) (away : Disjoint U T)
    (later : Later K ((Section.second U j₀ : Section I F).W) T)
    (par : Parade w K owner ρ b T J₁ W)
    (arms : Arms owner ρ U j₀ U₁) (members : Z.map Prod.fst = U₁.map (rowArm F j₀))

variable {M N : List (Net.Token I F)} {P P' : List I}
    (outer : Outer w)
    (steps : ∀ t ∈ Z, w.root t.2 = a)
    (distinct : ∀ t ∈ Z, ∀ i ∈ w.via, t.2 < i → w.ptr i < w.ptr t.2)

variable {W₁ : Stages I F} {clock : ℕ}

structure Highlight (w : Rack I F) (K : Matrix I I F) (owner : I → I)
    (ρ : I → ℕ) (f : I → F) (G : Finset I) (e : I → ℕ) (o : Mem ℕ)
    (a : ℕ) (J₁ J₂ : Net.Plan) : Prop where
  common : a ∈ w.X K f
  slot : ∀ k ∈ G, SeatOf K owner f ρ G (w.R K f) (w.V K f) (w.X K f) (w.D K f)
    w.vec w.label (w.sheet K f) a (J₁ ++ J₂) k (o (e k))
  later : ∀ k ∈ G, J₁.length ≤ o (e k)
  inj : Set.InjOn (o ∘ e) G
  one : Forested owner G

structure Timed (w : Rack I F) (j : I) (Z : List (Net.Token I F)) (U : List I)
    (G : Finset I) (e : I → ℕ) (o : Mem ℕ) (clock : ℕ) : Prop where
  arms : Z.map Prod.fst = U.map (rowArm F j)
  peers : ∀ k, k ∈ G ↔ k ∈ U
  seq : ∀ k ∈ G, ∃ M t N P Q, Z = M ++ t :: N ∧ U = P ++ k :: Q ∧
    M.map Prod.fst = P.map (rowArm F j) ∧ t.1 = rowArm F j k ∧
    Key w.vec (w.ptr t.2) k ∧ o (e k) = clock + M.length

variable (time : Timed w j₀ Z U₁ G e o clock)
include time

theorem Timed.inj : Set.InjOn (o ∘ e) G := by
  intro i m j n h
  obtain ⟨M,_,_,P,_,_,i₁,y,_,_,a⟩ := time.seq _ m
  obtain ⟨N,_,_,Q,_,_,j₁,z,_,_,b⟩ := time.seq _ n
  have my : M.length = P.length := by simpa using congrArg List.length y
  have nz : N.length = Q.length := by simpa using congrArg List.length z
  change o (e i) = o (e j) at h
  have eq : P.length = Q.length := by omega
  have q := congrArg (List.drop P.length) (i₁.symm.trans j₁)
  rw [List.drop_left,eq,List.drop_left] at q
  exact (List.cons.inj q).1

omit time in
include s v₀ s₁ fill wnd stall proper away later par arms outer steps distinct in
theorem highlight (z : Timed w j₀ Z U₁ G e o J₁.length) :
    Highlight w K owner ρ f G e o a J₁ (Net.inquire Z w.ptr ++ J₂) := by
  have all (i) (m : i ∈ G) := (z.peers i).mp m
  refine ⟨main_hub s s₁ fill wnd stall proper away later z.arms steps,?_,?_,z.inj,?_⟩
  · intro k m
    obtain ⟨M,t,N,P,Q,c,d,h,v,key,l⟩ := z.seq _ m
    rw [← List.append_assoc]
    exact seat s v₀ s₁ fill wnd stall proper away later par arms z.arms
      outer steps distinct c d h v all key l
  · intro k m
    obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := z.seq _ m
    omega
  intro k m
  have p (i) (h : i ∈ G) := (arms.star.2 i).mp ((arms.all i).mp (all _ h)).1
  exact ⟨fun h => ((arms.all _).mp (all _ m)).2 (h.symm.trans (p _ m)),
    fun _ y => (p _ m).trans (p _ y).symm⟩

end NR15.Root.Booth
