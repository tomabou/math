import WLMI.Recursion.RepairFactors
import WLMI.Recursion.SkinTools

/-! # A common interface to the two representations of the exchange graph -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Recover
open Function Finset Model Model.Build LV WLMI.Flag WLMI.Skin
variable {K : Type} [Field K] [DecidableEq K] {n d h k N l t r J : ℕ}
  {A : Pack K n r} {a : Colors n} {C : Skin.Board K n r}

abbrev In (K : Type) (n r l : ℕ) := Skin.Split.Kept K n r l × Memo n

def state (x : In K n r l) (p : Far.Hue n → K) :=
  let a := x.1.2.2.1
  let v := x.2.2.2.2
  (((fun i => v (pick a i)),(fun j => v (alt a j)),Flag.seed a x.1.2.1.2.2.2 v),
    ((fun i => p (pick a i)),(fun j => p (alt a j))),x.1.2.2.2)

def info (hn : 0 < n) (x : In K n r l) : Data K n (r+r) :=
  (factors hn x.1.2.1.1 x.1.2.2.1, state x (Far.distinguish x.1.1 x.2.2.1))

def fee (n l t : ℕ) := 11000*t+50000*(n+1)*(Ordering.levels (n+n)+l+1)

def infoCode (T : Skin.Kit K n r t) (hn : 0 < n) :
    Build K (info (K:=K) (l:=l) (r:=r) hn) (fee n l t) := by
  apply Build.limit
  · apply pair
    · exact (pair (atom .fst).proj₂.proj₁.proj₁ (atom .fst).proj₂.proj₂.proj₁).seq (factorsCode T hn)
    · apply Build.share (f:=fun x : In K n r l => Far.distinguish x.1.1 x.2.2.1) (g:=state)
      · exact (pair (atom .fst).proj₁ (atom .snd).proj₂.proj₁).seq (Far.nameCode hn)
      · unfold state
        dsimp only [pick,alt]
        apply pair
        · apply pair
          · apply table; chrom
          · apply pair
            · apply table; chrom
            · unfold Flag.seed pick; apply table; chrom
        · apply pair
          · apply pair
            · apply table; chrom
            · apply table; chrom
          · chrom
  · unfold fee; norm_num; ring_nf; omega

def back (z : In K n r l × Wt n) :=
  Flag.patchD (showCut z.1.1.2.1) z.1.2 z.2

def backCode (hn : 0 < n) :
    Build K (@back K _ n r l) (Far.priceFee n) := by
  apply Build.limit
  · unfold back Flag.patchD
    apply pair
    · chrom
    · apply pair
      · exact (pair (atom .fst).proj₁.proj₂.proj₁.proj₂.proj₁ (atom .fst).proj₂.proj₂.proj₁).seq
          (Far.lexCode hn)
      · apply pair
        · chrom
        · apply colorTable; unfold adjustZ; chrom
  · unfold Far.priceFee; ring_nf; omega

theorem graph_eq (hn : 0 < n) {x : In K n r l} (hs : Distinct x.1.1) (hh : n+n < 2^l)
    (ha : law (view x.1.2.1.1) (pick x.1.2.2.1)) :
    (info hn x).graph = Flag.length x.1.2.2.1 x.2.2.2.2 x.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2
      (adjacent (chart (view x.1.2.1.1) (pick x.1.2.2.1)) x.1.2.2.1) := by
  funext i j
  simp only [Data.graph,Data.edge,info,state,Flag.length,Flag.slack,Goal,adjacent,
    factors_ok hn ha,Far.separates hs hh]
  split_ifs <;> simp_all [eq_comm]

end WLMI.Recover
end

/-! # Restoring certificates on a low-rank family -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Recover
open Function Finset Model Model.Build LV WLMI.Flag WLMI.Skin
variable {K : Type} [Field K] [DecidableEq K] {n d h k N l t r J : ℕ}
  {A : Pack K n r} {a : Colors n} {C : Skin.Board K n r}

variable (T : Skin.Kit K n r t) (G : Three.Gear n N h k)

theorem distances_any (v : Data K n d) :
    (distances G d l).Gives l v (Three.risk n N) (time n d h l k) (fun _ => True) := by
  have hl : Three.Laws v.make (fun _ => True) (fun _ => True) := by
    constructor <;> intros <;> trivial
  have hs := Three.seek_ok (l:=l) G hl
  apply Jet.Gives.applyB fetchCode (Jet.Gives.input build (x:=v) hs)
  intros; trivial

def sew : Jet K (In K n r l) (Memo n) :=
  (((distances G (r+r) l).input (infoCode T G.pos)).carry).applyB (backCode G.pos)

def cost (n r h k l t : ℕ) := fee n l t+time n (r+r) h l k+3+2+Far.priceFee n
@[simp] theorem tape : (sew (l:=l) T G).cost = (bits N l).cost := rfl

variable {s : Alphabet K l} {P : Policy} {W : Family K n} {w : Wt n}
  {a c : Colors n} {ρ τ H B E M L : ℝ} {z : Cut K n r} {b : Memo n}

theorem holds (hs : Distinct s) (hl : n+n < 2^l)
    (hx : Worked W w a c (showCut z) L H B)
    (hd : Flag.Success (law (view z.1)) w a c b (amp P.span*τ) E M)
    (he : 0 ≤ E) (hm : 0 ≤ M) (hh : 0 ≤ H) :
    (distances G (r+r) l).Gives l (info G.pos ((s,z,c,E,M),b))
      (Three.risk n N) (time n (r+r) h l k) (Condition (showCut z) b c a E M H) := by
  by_cases ha : c = a
  · subst c
    let x : In K n r l := ((s,z,a,E,M),b)
    have hg := graph_eq G.pos (x:=x) hs hl hx.live
    have hf : Damp.Fits (info G.pos x).graph (info G.pos x).2.1.2.2 (H+M) := by
      rw [hg]
      exact FitsLength (hx.checks rfl) (hd.valid.checks rfl) hx.face.old
        hd.valid.face hd.valid.live ((hx.exact rfl).trans (hd.valid.exact rfl).symm)
        he hm hh (displayed hx.live)
    have hk := distances_ok (l:=l) G (v:=info G.pos x) he hm hf
    rw [hg] at hk
    exact hk.weaken (fun _ h _ => h) le_rfl le_rfl
  · exact (distances_any G _).weaken (fun _ _ h => (ha h).elim) le_rfl le_rfl

theorem sew_ok (hl : n+n < 2^l) (hs : Distinct s)
    (ha : Advance P W w a c ρ (showCut z)) (hτ : 0 ≤ τ) (ht : τ ≤ ρ)
    (hd : Answers P (view z.1) w a c τ b) :
    (sew T G).Gives l ((s,Skin.Split.life P z c τ),b) (Three.risk n N) (cost n r h k l t)
      (Answers P W w a c τ) := by
  obtain ⟨H,B,hx,hh,hb⟩ := ha
  have he := mul_nonneg (amp_pos P.error).le hτ
  have hm := mul_nonneg (amp_pos P.margin).le hτ
  have hk := holds G (P:=P) (τ:=τ) hs hl hx hd he hm hh
  apply Jet.Gives.applyB (backCode G.pos) (Jet.Gives.input (infoCode T G.pos)
    (x:=((s,Skin.Split.life P z c τ),b)) hk).carry
  rintro ⟨x,y⟩ ⟨rfl,hy⟩
  apply patchD_ok hx hd he hm _ hy
  apply le_trans _ hb
  have := amp_pos P.margin
  gcongr

end WLMI.Recover
end
