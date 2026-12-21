import WLMI.Blocking.BandsDeck

/-! # Cost of local availability and point deletion -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}
variable {A I I₀ : Finset (Node n)} {C : Height (n+n)}
open Delay (Vec)
open LV
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {hn : 0 < n} {s r₀ M χ : ℕ} {P : Page K n d k}
  {Q : Type}
open Model Model.Build
variable (J : Rack K n h)

def light {X : Type} : Build K (fun _ : X => lamps J ∅) (1000*(n+1)*(h+1)) := by
  apply Build.limit
  · refine (pair ((table (f:=fun (_ : X) _ => true) (atom .yes)).seq J.row.make) ((table (f:=fun (_ : X) _ => true) (atom .yes)).seq J.col.make)).equal ?_
    intro x; simp [lamps]
  · ring_nf; omega

def lampCode : Build K (fun z : Lamps J × Node n => lamp J z.1 z.2) (300*(h+1)) := by
  apply Build.limit
  · apply (casesS (p:=fun z : Lamps J × Node n => z.2)
      (f:=fun z i => J.row.get z.1.1 i) (g:=fun z e => J.col.get z.1.2 e)
      (atom .snd)
      ((pair (atom .fst).proj₁.proj₁ (atom .snd)).seq J.row.peek)
      ((pair (atom .fst).proj₁.proj₂ (atom .snd)).seq J.col.peek)).equal
    intro z; cases z.2 <;> rfl
  · omega

def markCode : Build K (fun z : Lamps J × Node n => mark J z.1 z.2) (300*(h+1)) := by
  apply Build.limit
  · apply (casesS (p:=fun z : Lamps J × Node n => z.2)
      (f:=fun z i => (J.row.set z.1.1 i false,z.1.2))
      (g:=fun z e => (z.1.1,J.col.set z.1.2 e false))
      (atom .snd)
      (pair (Chase.setCode J.row (atom .fst).proj₁.proj₁ (atom .snd) (atom .no))
        (atom .fst).proj₁.proj₂)
      (pair (atom .fst).proj₁.proj₁
        (Chase.setCode J.col (atom .fst).proj₁.proj₂ (atom .snd) (atom .no)))).equal
    intro z; cases z.2 <;> rfl
  · omega

def eraseCode : Build K (fun z : Cache J d k l × Node n => erase J z.1 z.2)
    (600*(h+1)+Ribbon.eraseFee (d+k) h l) := by
  apply Build.limit
  · unfold erase
    apply pair (atom .fst).proj₁
    apply pair
    · apply (casesS (p:=fun z : Cache J d k l × Node n => z.2)
        (f:=fun z _ => z.1.2.1)
        (g:=fun z e => Ribbon.erase J.tree z.1.1 z.1.2.1 e) (atom .snd)
        (atom .fst).proj₁.proj₂.proj₁
        ((pair (atom .fst).proj₁.proj₁ (pair (atom .fst).proj₁.proj₂.proj₁ (atom .snd))).seq
          (Ribbon.eraseCode J.tree))).equal
      intro z; cases z.2 <;> rfl
    · exact (pair (atom .fst).proj₂.proj₂ (atom .snd)).seq (markCode J)
  · omega

def checkCode : Build K (fun z : Deck J d k l × Node n =>
    lamp J z.1.2.2.2.2 z.2) (400*(h+1)) :=
  ((pair (atom .fst).proj₂.proj₂.proj₂.proj₂ (atom .snd)).seq (lampCode J)).limit (by omega)

def zapCode : Build K (fun z : Deck J d k l × Node n => zap J z.1 z.2)
    (700*(h+1)+Ribbon.eraseFee (d+k) h l) :=
  (pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₁
    ((pair (atom .fst).proj₂.proj₂ (atom .snd)).seq (eraseCode J)))).limit (by omega)

def numberCode (k : ℕ) : Build K (fun z : Height (n+n) × Node n => number k z.1 z.2) 100 := by
  apply Build.limit
  · apply (casesS (p:=fun z : Height (n+n) × Node n => z.2)
      (f:=fun _ _ => k) (g:=fun z e => z.1 e)
      (K:=K) (atom .snd) (natural k)
      (Build.read (atom .fst).proj₁ (atom .snd))).equal
    intro z; cases z.2 <;> rfl
  · decide

def atRegion (lo w : ℕ) (v : Deck J d k l × Node n) :=
  let r := number k v.1.2.1.group v.2
  decide (lo ≤ r) && !(decide (lo+w ≤ r))

def site (d k l lo w : ℕ) : Site K (Deck J d k l) (Node n) 500 where
  test := atRegion J lo w
  code := by
    let f : Build K (fun z : Deck J d k l × Node n => number k z.1.2.1.group z.2) 150 :=
      ((pair (atom .fst).proj₂.proj₁.proj₂.proj₂.proj₂ (atom .snd)).seq
        (numberCode k)).limit (by decide)
    exact (bandB (natLE (natural _) f) (bn (natLE (natural _) f))).limit (by decide)

theorem site_ok (α : Alphabet K l) (P : Page K n d k) (o : Perm (n+n)) (L lo w : ℕ) :
    (site J d k l lo w).At (fun u => deck J α P o L u ∅) (region k P.group lo w) := by
  intro u v
  apply Bool.eq_iff_iff.mpr
  simp only [site,atRegion,deck,decide_eq_true_eq,mem_region,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,not_le]

end WLMI.Bands
end

/-! # One leaf or crossing port with a common charge per query -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}
variable {A I I₀ : Finset (Node n)} {C : Height (n+n)}
open Delay (Vec)
open LV
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {hn : 0 < n} {s r₀ M χ : ℕ} {P : Page K n d k}
  {Q : Type}
open Model Model.Build
variable (J : Rack K n h)

abbrev Ask (d k l : ℕ) (Q : Type) := Deck J d k l × Node n × Q

def look (lo w : ℕ) (z : Ask J d k l (Vec K (d+k))) :=
  probe J.tree z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 lo w z.2.1 z.2.2

def readCode (lo w : ℕ) : Build K (fun z : Ask J d k l (Vec K (d+k)) × Fin n =>
    Bands.read J.tree z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2.1 z.1.2.2 lo w z.2)
    (2000*(h+1)+Ribbon.rangeFee (d+k) h l) := by
  apply Build.limit
  · unfold Bands.read
    apply Build.seq (q:=Ribbon.rangeCode J.tree)
      (f:=fun z : Ask J d k l (Vec K (d+k)) × Fin n =>
        (z.1.1.2.2.1,(z.1.1.2.2.2.1,z.1.2.2),limits h z.1.1.2.2.1 z.1.1.2.1.gates.1.cost
          z.1.1.2.1.group (z.1.1.2.1.gates.1.x z.2) lo w))
    apply pair
    · scalar
    · apply pair
      · scalar
      · apply Build.seq (q:=limitsCode h lo w)
          (f:=fun z : Ask J d k l (Vec K (d+k)) × Fin n =>
            (z.1.1.2.2.1,z.1.1.2.1.gates.1.cost,z.1.1.2.1.group,z.1.1.2.1.gates.1.x z.2))
        unfold Page.gates Portal.Header.x Portal.Header.cost Page.group; scalar
  · omega

def lookCode (lo w : ℕ) : Build K (look (d:=d) (k:=k) (l:=l) J lo w)
    (3000*(h+1)+Ribbon.rangeFee (d+k) h l) := by
  apply Build.limit
  · unfold look probe
    apply Conga.bindO (f:=fun (z : Ask J d k l (Vec K (d+k))) i =>
      (Bands.read J.tree z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.2.2 lo w i).map col)
    · exact (pair (atom .fst).proj₂.proj₁.proj₁ (atom .snd).proj₁).seq sourceCode
    · exact mapO (g:=fun _ => col) (readCode J lo w) (Build.right (atom .snd))
  · omega

def pay (d k h l M χ : ℕ) :=
  5000*(h+1)+Ribbon.rangeFee (d+k) h l+Ribbon.eraseFee (d+k) h l+
    4000*(M+1)*(d+k+1)+rowFee d k M χ

def askCode (lo w : ℕ) {r : Page K n d k × Q → Vec K (d+k)}
    (u : Build K r (3000*(M+1)*(d+k+1))) (χ : ℕ) :
    Build K (fun z : Ask J d k l Q =>
       look J lo w (z.1,z.2.1,r (z.1.2.1,z.2.2))) (pay d k h l M χ) := by
  apply Build.limit
  · exact (pair (atom .fst) (pair (atom .snd).proj₁
      ((pair (atom .fst).proj₂.proj₁ (atom .snd).proj₂).seq u))).seq (lookCode J lo w)
  · unfold pay; ring_nf; omega

def port (l M χ lo w s t : ℕ) {r : Page K n d k × Q → Vec K (d+k)}
    (u : Build K r (3000*(M+1)*(d+k+1))) :
    Port K (Deck J d k l) (Deck J d k l) (Node n) Q 500 (pay d k h l M χ) where
  site := site J d k l s t
  fresh z := z
  new := (atom .copy).limit (by decide)
  alive z := lamp J z.1.2.2.2.2 z.2
  check := (checkCode J).limit (by unfold pay; omega)
  drop z := zap J z.1 z.2
  zap := (zapCode J).limit (by unfold pay; omega)
  probe z := look J lo w (z.1,z.2.1,r (z.1.2.1,z.2.2))
  look := askCode J lo w u χ

end WLMI.Bands
end

/-! # Port contract for both leaves and crossings -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}
variable {A I I₀ : Finset (Node n)} {C : Height (n+n)}
open Delay (Vec)
open LV
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {s r₀ M χ : ℕ} {P : Page K n d k}
  {Q : Type}
open Model Model.Build
variable (J : Rack K n h)

def seed (α : Alphabet K l) (P : Page K n d k) (o : Perm (n+n)) (L : ℕ) :=
  fun u => deck J α P o L u ∅

def passthrough (M : ℕ) :
    Build K (fun z : Page K n d k × Vec K (d+k) => z.2) (3000*(M+1)*(d+k+1)) :=
  (atom .snd).limit (by ring_nf; omega)

variable (g : Scene S x y p q L b c G B c₀ R o)
  (hh : n+n ≤ 2^h) (hn : 0 < n) (a : Height n) (α : Alphabet K l)

abbrev input (S : Pair K n (n+n)) (x y : Wt n) (p q : Wt (n+n)) (L : ℕ)
    (a b : Height n) (c : Height (n+n)) (B : Panel.Pack K n d k) (c₀ : Height (n+n))
    (R : Perm k) (o : Perm (n+n)) (α : Alphabet K l) :=
  seed J α (sheet S x y p q L a b c B c₀ R) o L

include g hh hn

theorem Scene.tracked (lo w s t a₀ b₀ : ℕ)
    {r : Page K n d k × Q → Vec K (d+k)} (u : Build K r (3000*(M+1)*(d+k+1)))
    (req : Node n → Q)
    (eq : ∀ v, r (sheet S x y p q L a b c B c₀ R,req v) =
      query hn (sheet S x y p q L a b c B c₀ R) a₀ b₀ v)
    (l₀ : region k (level B c₀) lo w ⊆ region k (level B c₀) a₀ b₀)
    (s₀ : region k (level B c₀) s t ⊆ region k (level B c₀) a₀ b₀) :
    Tracked (port J l M χ lo w s t u) (input J S x y p q L a b c B c₀ R o α)
      (region k (level B c₀) lo w) (region k (level B c₀) s t) G req (n+n) := by
  let I := region k (level B c₀) lo w
  let P := sheet S x y p q L a b c B c₀ R
  refine ⟨site_ok J α P o L s t,fun u A => deck J α P o L u (I \ A),?_,?_,?_,?_⟩
  · intro v; rw [sdiff_self]; rfl
  · intro v A ha i hi
    change lamp J (lamps J (I \ A)) i = _
    rw [lamp_ok]
    have e : i ∈ I := hi
    simp [e]
  · intro v A ha i hi
    rw [diff_erase ha hi]
    exact zap_ok J g.ranked.ok α v _ _
  · intro A ha i hi
    change Likely (fun v : Bits (n+n) l =>
      probe J.tree P o (image J.tree P o L v (I \ A)) lo w i (r (P,req i)) =
        (front G I A i).map Prod.snd) _
    have hz : r (P,req i) = query hn P a₀ b₀ i := eq i
    simp only [hz]
    exact g.probed (a:=a) (A:=A) (l:=l) J.tree hh hn lo w a₀ b₀ l₀ (s₀ hi)

def solo (d k l M χ lo : ℕ) :=
  port (d:=d) (k:=k) J l M χ lo M lo M (queryCode hn lo M)

theorem Scene.solo (lo : ℕ) :
    Tracked (Bands.solo J hn d k l M χ lo) (input J S x y p q L a b c B c₀ R o α)
      (region k (level B c₀) lo M) (region k (level B c₀) lo M) G id (n+n) :=
  g.tracked J hh hn a α lo M lo M lo M _ id (fun _ => rfl) Subset.rfl Subset.rfl

def crossing (d k l M χ lo w : ℕ) :=
  port (d:=d) (k:=k) J l M χ lo w (lo+w) w (passthrough M)

theorem Scene.crossing (lo w : ℕ) :
    Tracked (Bands.crossing J d k l M χ lo w) (input J S x y p q L a b c B c₀ R o α)
      (region k (level B c₀) lo w) (region k (level B c₀) (lo+w) w) G
      (query hn (sheet S x y p q L a b c B c₀ R) lo (2*w)) (n+n) := by
  apply g.tracked (χ:=χ) J hh hn a α lo w (lo+w) w lo (2*w) (passthrough M) _ (fun _ => rfl)
  · rw [← join]; exact subset_union_right
  · rw [← join]; exact subset_union_left

end WLMI.Bands
end

/-! # Instantiating batch transformations for the serialized pipeline -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}
variable {A I I₀ : Finset (Node n)} {C : Height (n+n)}
open Delay (Vec)
open LV
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {s r₀ M χ : ℕ} {P : Page K n d k}
  {Q : Type}
open Model Model.Build
variable (J : Rack K n h)

variable {u₁ b₀ j₀ : ℕ}

def repack (z : Deck J d k l × (Fin b₀ → Node n)) : Block K n d k l b₀ :=
  (z.1.1,z.1.2.1,z.2)

def repackCode : Build K (repack (d:=d) (k:=k) (l:=l) (b₀:=b₀) J) 50 := by
  apply Build.limit
  · unfold repack; scalar
  · decide

def device (hn : 0 < n) (W : Tile K l d k b₀ u₁ χ) (lo M : ℕ) :
    Batch.Press K (Deck J d k l) (Node n) (Vec K (d+k)) b₀ (pay d k h l M χ) where
  transform z := group hn W lo M (repack J z)
  code := ((repackCode J).seq (groupCode hn W lo M)).limit (by
    unfold pay; rw [mul_add _ _ (rowFee ..)]
    have hb := W.pos
    exact Nat.add_le_add_right (le_trans
      (show 50 ≤ 5000*(h+1)+Ribbon.rangeFee (d+k) h l+Ribbon.eraseFee (d+k) h l+
        4000*(M+1)*(d+k+1) by omega) (Nat.le_mul_of_pos_left _ hb)) _)

theorem ready (hn : 0 < n) (W : Tile K l d k b₀ (2*2^j₀) χ) (lo M : ℕ)
    (α : Weave.Good K l) (P : Page K n d k) (o : Perm (n+n)) (L : ℕ) :
    Batch.Ready (device J hn W lo M) (seed J α.val P o L)
      (query hn P lo (2*(M*2^j₀))) := by
  intro u f
  rw [show 2*(M*2^j₀) = M*(2*2^j₀) by ring]
  exact group_ok hn W α P f lo M

def startNode (hn : 0 < n) :
    Build K (fun _ : Deck J d k l => (row ⟨0,hn⟩ : Node n)) 10 :=
  (Build.left (atom (.index _))).limit (by decide)

abbrev Supplied (K : Type) [Field K] [DecidableEq K] (l d k b₀ j₀ χ : ℕ) :=
  ∀ j < j₀, Tile K l d k (2*(b₀*2^j)) (2*2^j) χ

def Works (lo b₀ M χ cap : ℕ) (m : Line K (Deck J d k l) (Node n) 500 j₀) : Prop :=
  ∀ {S : Pair K n (n+n)} {x y : Wt n} {p q : Wt (n+n)} {L : ℕ}
    {b : Height n} {c c₀ : Height (n+n)} {G : Node n → List (Node n)}
    {B : Panel.Pack K n d k} {R : Perm k} {o : Perm (n+n)},
    Scene S x y p q L b c G B c₀ R o → ∀ (a : Height n) (α : Weave.Good K l),
      Sound m (input J S x y p q L a b c B c₀ R o α.val) G
        (region k (level B c₀) lo (M*2^j₀)) (b₀*2^j₀) (pay d k h l M χ) (n+n) cap

end WLMI.Bands
end

/-! # Composing the verified ports through the full priority tree -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Bands
open Function Finset Layer Chase Flow WLMI.Ordering
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
  {G : Node n → List (Node n)} {z : Node n} {B : Panel.Pack K n d k}
  {R : Perm k} {o : Perm (n+n)} {h l lo w : ℕ}
variable {A I I₀ : Finset (Node n)} {C : Height (n+n)}
open Delay (Vec)
open LV
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {s r₀ M χ : ℕ} {P : Page K n d k}
  {Q : Type}
open Model Model.Build
variable (J : Rack K n h)
variable {u₁ b₀ j₀ cap : ℕ}

def assembleCode (hn : 0 < n) (W : Supplied K l d k b₀ j₀ χ) (lo M cap : ℕ) :
    Line K (Deck J d k l) (Node n) 500 j₀ := by
  induction j₀ generalizing lo with
  | zero => exact single (solo J hn d k l M χ lo)
  | succ j ih =>
    let w := M*2^j
    let s : Supplied K l d k b₀ j χ := fun i hi => W i (Nat.lt_succ_of_lt hi)
    exact line (ih s (lo+w)) (ih s lo) (site J d k l lo (2*w)) (crossing J d k l M χ lo w)
      (device J hn (W j (Nat.lt_succ_self j)) lo M) (startNode J hn) cap

theorem assemble (hn : 0 < n) (hh : n+n ≤ 2^h) (hb : 0 < b₀)
    (W : Supplied K l d k b₀ j₀ χ) (lo M cap : ℕ) :
    Works J lo b₀ M χ cap (assembleCode J hn W lo M cap) := by
  induction j₀ generalizing lo with
  | zero =>
    intro S x y p q L b c c₀ G B R o g a α
    rw [pow_zero,mul_one]
    exact single_ok (g.solo J hh hn a α.val lo)
  | succ j ih =>
    let w := M*2^j
    let s : Supplied K l d k b₀ j χ := fun i hi => W i (Nat.lt_succ_of_lt hi)
    let t := W j (Nat.lt_succ_self j)
    intro S x y p q L b c c₀ G B R o g a α
    have hz : (site J d k l lo (2*w)).At (input J S x y p q L a b c B c₀ R o α.val)
        (region k (level B c₀) (lo+w) w ∪ region k (level B c₀) lo w) := by
      rw [join]; exact site_ok J α.val (sheet S x y p q L a b c B c₀ R) o L lo (2*w)
    rw [show M*2^(j+1)=2*w by unfold w; ring,← join,
      show b₀*2^(j+1)=2*(b₀*2^j) by ring]
    intro X f
    exact line_ok (startNode J hn) (g.divide lo w) (by positivity)
      (ih s (lo+w) g a α) (ih s lo g a α) hz (g.crossing J hh hn a α.val lo w)
      (ready J hn t lo M α (sheet S x y p q L a b c B c₀ R) o L) f

def handler (hn : 0 < n) (hh : n+n ≤ 2^h)
    (m : Line K (Deck J d k l) (Node n) 500 j₀) :
    Handler K (Deck J d k l) n h 500 j₀ :=
  ⟨hn,hh,by decide,fun z => z.2.1.1,(atom .snd).proj₁.proj₁.limit (by decide),m⟩

theorem Works.search {line₀ : Line K (Deck J d k l) (Node n) 500 j₀}
    (hw : Works J 0 b₀ M χ (Flow.limit (size n) j₀) line₀)
    (hn : 0 < n) (hh : n+n ≤ 2^h) (ht : k < M*2^j₀)
    (g : Scene S x y p q L b c G B c₀ R o)
    {d₀ : ℕ} (hr : Running D (partition K n) p q L T (work S x y ((a,b,c),d₀,none)))
    (hs : S.2.1 = partition K n) (α : Weave.Good K l) :
    let m := handler J hn hh line₀
    let seed := input J S x y p q L a b c B c₀ R o α.val
    ∃ t z, Trip S x y p q L T ((a,b,c),d₀,none) t z ∧
      Likely (fun u => ((m.code L).program.run (seed u,d₀)).1 = z ∧
        ((m.code L).program.run (seed u,d₀)).2 ≤
          charge n h 500 (pay d k h l M χ) (b₀*2^j₀) j₀ t)
        (Top.risk (size n) (n+n) j₀) := by
  have h := @hw S x y p q L b c c₀ G B R o g a α
  rw [full _ _ ht] at h
  exact Handler.ok (seed:=input J S x y p q L a b c B c₀ R o α.val) (handler J hn hh line₀) g.graph hr hs (fun _ => rfl) h

end WLMI.Bands
end
