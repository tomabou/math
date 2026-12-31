import Rank2.Internal.Fork

/-! Account separately for a successful pivot and a split. The
same work bound covers either branch after charging accepted probes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {m w h n W : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {x : D K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {i z u o : Fin m} {P X Y S : Set (Fin m)}
    {σ : Fin m → Fin m} {q : Query D m} {c : Program D m} {b : Bool}

def paintInput (D : Wire) (m : ℕ) : Code (Branch D m) (Paint D m) :=
  let q : Code (Branch D m) (Request D m) := .fst
  let a : Code (Branch D m) (Report m) := .snd
  .pair (q.seq .fst) (.pair (a.seq .fst)
    (.pair (((a.seq .snd).seq .snd).seq .fst) (((q.seq .snd).seq .snd).seq .fst)))

def failed (D : Wire) (m : ℕ) : Code (Branch D m) Flag :=
  .seq (.seq .snd .snd) .fst

def review (q : Query D m) (c : Program D m) : Code (Branch D m) (Track m) :=
  .cond (failed D m)
    (.keep (.seq (paintInput D m) (shade q m le_rfl)) (divide c)) (accept c)

theorem Valid.paintInput (hq : Valid g q x G w h) (p : Priority G) (σ : Fin m → Fin m)
    (o i z u : Fin m) (P X Y : Set (Fin m)) :
    Cost g (paintInput D m) (request x p σ o P X,report i z true u Y)
      (paint x p σ i z u P) 0 h := by
  have hl := Peek.fst (A := Request D m) (B := Report m)
    g (request x p σ o P X) (report i z true u Y)
  have hr := Peek.snd (A := Request D m) (B := Report m)
    g (request x p σ o P X) (report i z true u Y)
  exact ((hl.left.cost (hq.world p σ)).pair ((hr.left.cost (h := 0) ⟨trivial,trivial⟩).pair
    ((hr.right.right.left.cost (h := 0) trivial).pair
      (hl.right.right.left.cost (low_mask g P))))).weaken le_rfl (by omega)

theorem failed_ok (g : Gauge K) (x : D K) (p : Priority G) (σ : Fin m → Fin m)
    (o i z u : Fin m) (P X Y : Set (Fin m)) (b : Bool) :
    Tests g (failed D m) (request x p σ o P X,report i z b u Y) (b = true) 0 0 :=
  Tests.make ((Peek.snd (A := Request D m) (B := Report m)
    g (request x p σ o P X) (report i z b u Y)).right.left.cost (h := 0) trivial) Iff.rfl

theorem Valid.review (hq : Valid g q x G w h) (hs : Ordered p σ)
    (hc : Solves g c x p σ w h n) (ho : o ∉ P) (hn : P.ncard ≤ n+1)
    (hp : p.Base i z P) (hx : Pending G P X) (hy : ReplyOK (AllFit G i z P) X Y b u)
    (hw : W+Y.ncard*(P.ncard*(w+29)) ≤ 2+m*7+(X.ncard+1)*(P.ncard*(w+29))) :
    ∃ f a, Works p o P f ∧
      Cost g (review q c) (request x p σ o P X,report i z b u Y) f a h ∧
       W+20*m+13+a ≤ bill m w P.ncard X.ncard := by
  have hY := (hx.attach hp.outside).checked hy.verified hy.sub
  have ht := failed_ok g x p σ o i z u P X Y b
  cases b with
  | false =>
    have he := hy.result.2 rfl
    subst Y
    have h₁ : Pending G P {z} := by simpa using hY
    have h₂ := h₁.done hp
    obtain ⟨f,hf,hf'⟩ := hq.accept hc hp h₂ ho hn X u
    rw [Set.ncard_empty] at hw
    have hz : (insert i ({z} : Set (Fin m))).ncard ≤ 2 := by
      have hb := Set.ncard_insert_le i ({z} : Set (Fin m))
      simpa using hb
    have hh := Bill.push (slots_le P) (drop_card hp.mem) hz hw
    refine ⟨f,1+(m*3+7+bill m w (P \ {i}).ncard (insert i ({z} : Set (Fin m))).ncard),
      hf,?_,?_⟩
    · exact (ht.neg (by decide) hf').weaken (by omega) (by omega)
    · unfold overhead at hh; rw [Nat.mul_add] at hh; omega
  | true =>
    have hu := hy.result.1 rfl
    obtain ⟨S,hS,htint⟩ := hq.separate hs hp (hx.external (hy.sub hu.1)) hu.2
    obtain ⟨f,hf,hd⟩ := hq.divide hc hp ho hn hY hS X u
    have ha := hq.paintInput p σ o i z u P X Y
    obtain ⟨h₁,h₂,h₃⟩ := split_size hS
    have he : P \ (P \ S) = S := by
      ext x
      have := @hS.sub x
      simp only [Set.mem_sdiff]
      tauto
    have h₄ := remain_size (P := P) (X := Y) (S := S) (z := z)
    have h₅ := remain_size (P := P) (X := Y) (S := P \ S) (z := z)
    rw [he] at h₅
    have hh := Bill.split (slots_le P) h₁ h₂ h₃ h₄ h₅ hw
    refine ⟨f,1+(m*(w+53)+(m*33+4+branches m w P S Y z)),hf,?_,?_⟩
    · exact (ht.pos rfl ((ha.seq htint).keep hd)).weaken (by omega) (by omega)
    · unfold branches
      unfold overhead at hh
      rw [Nat.mul_add] at hh ⊢
      omega

end Rank2.Internal.Cut

