import WLMI.Delay.SpineBill

/-! # Finding primal and dual panels with a costed column profile -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Matrix Function Gauss Skin WLMI.Flag Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n r k h l t a b L : ℕ} {X : Type}
  {Y : Mat K r n} {z : Wt (n+n)} {A : Pack K n r} {M : Sq K r} {N : Mat K r (n+r)}
  {w : Wt r} {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}

structure Select (K : Type) [Field K] [DecidableEq K] (n r t : ℕ) where
  pos : 0 < n
  find : Mat K r (n+r) → Wt (n+r) → (Fin r → Fin (n+r))
  code : Build K (fun z : Mat K r (n+r) × Wt (n+r) => find z.1 z.2) t
  ok : ∀ B p e, Normalize.Sees B p (find B p) e
  mul : MM.Product K r (n+r) r t
  base : (n+r+1)*(r+1) ≤ t

def select (P : Scheme K (2*(r+r)) L) (hL : 0 < L) (hr : 0 < r) (hn : 0 < n) :
    Select K n r (baseTime L (n+r) r) := by
  let R := picker P hL hr (Nat.le_add_left r n)
  let T := Skin.kit P hL hr (n+r)
  refine ⟨hn,R.1,R.2.2.limit ?_,R.2.1,T.back,?_⟩
  · have hh := Skin.absorb hL n r
    unfold baseTime at hh ⊢; ring_nf at hh ⊢; omega
  · exact (Nat.mul_le_mul_right _ (show n+r+1 ≤ n+r+r+1 by omega)).trans T.base

variable (Q : Select K n r t) (T : Skin.Kit K n r a)

def redPanel (A : Pack K n r) : Spine.Panel K n r :=
  let v := Q.find (guide A.2.1) (zeros (fun _ => 1) r)
  Spine.panel ⟨0,Q.pos⟩ A.2.1 v

theorem panel_ok (A : Pack K n r) : Spine.Spans (redPanel Q A) (front (view A)) :=
  Spine.panel_ok (A:=A) (q:=fun _ => 1) _ (fun _ => by norm_num) (Q.ok _ _)

def chooseCode (j : Fin n) : Build K (fun z : Fin (n+r) => Spine.choose j z) 30 := by
  apply Build.limit
  · refine' (casesS (K := K) (p:=fun z : Fin (n+r) => (slot n r).symm z)
      (f:=fun _ i => i) (g:=fun _ _ => j) _ _ _).equal _
    rotate_left 3
    · exact atom .separate
    · exact atom .snd
    · exact atom (.index j)
    · intro z; unfold Spine.choose; cases (slot n r).symm z <;> rfl
  · decide

def panelBuild (j : Fin n) : Build K
    (fun x : Mat K r n × (Fin r → Fin (n+r)) => Spine.panel j x.1 x.2) (3000*a) := by
  apply Build.limit
  · unfold Spine.panel
    apply Build.pair
    · apply Build.table
      exact (Build.read (atom .fst).proj₂ (atom .snd)).seq (chooseCode j)
    · exact Gauss.times T.back (((Build.pair ((Build.pair (atom .fst) (Build.table (f:=fun _ (_ : Fin n) => (0:ℝ)) (atom .zero))).seq guideCode).proj₁
        (atom .snd)).seq Normalize.minorCode).seq T.invert) (atom .fst)
  · have := T.base; ring_nf at *; omega

def redCode : Build K (redPanel Q) (6000*(t+a)) := by
  apply Build.limit
  · exact (Build.pair (atom .snd).proj₁
      (((Build.pair (atom .snd).proj₁ (Build.table (atom .one))).seq guideCode).seq Q.code)).seq
      (panelBuild T ⟨0,Q.pos⟩)
  · have := Q.base; ring_nf at *; omega

def negCode : Build K (fun x : Wt n => -x) (10+n*20) := by
  apply Build.limit
  · apply Build.table; simp only [Pi.neg_apply]; chrom
  · omega

def shiftCode : Build K (fun x : Wt (n+n) => shift x) (50+200*n) := by
  apply Build.limit
  · exact radd (atom .one) (negCode.seq peakCode)
  · omega

def redWtCode : Build K (@onRed n) (100+400*n) := by
  apply Build.limit
  · apply share (p:=shiftCode) (g:=fun x t i => x (tag1 i)+t)
    apply Build.table; unfold tag1; chrom
  · omega

def blueWtCode : Build K (@onBlue n) (100+400*n) := by
  apply Build.limit
  · apply share (p:=shiftCode) (g:=fun x t i => x (tag0 i)+t)
    apply Build.table; unfold tag0; chrom
  · omega

def markCode : Build K (fun x : Wt (n+n) × Wt r => mark x.1 x.2) (1000*(n+r+1)) := by
  apply Build.limit
  · exact (Build.pair ((atom .fst).seq blueWtCode) (atom .snd)).seq (catCode n r)
  · omega

def scoresCode : Build K (fun x : Wt (n+n) × Wt r × (Fin n → Fin (n+r)) =>
    scores x.1 x.2.1 x.2.2) (2000*(n+r+1)) := by
  apply Build.limit
  · apply share (f:=fun x : Wt (n+n) × Wt r × (Fin n → Fin (n+r)) =>
        (mark x.1 x.2.1,shift x.1)) (g:=fun x t i => t.1 (x.2.2 i)-t.2)
    · exact Build.pair ((Build.pair (atom .fst) (atom .snd).proj₁).seq markCode)
        ((atom .fst).seq shiftCode)
    · apply Build.table; chrom
  · omega

end WLMI.Copanel
end

/-! # The dual matrix and its minimum-price panel -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Matrix Function Gauss Skin WLMI.Flag Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n r k h l t a b L : ℕ} {X : Type}

variable (Q : Select K n r t) (T : Skin.Kit K n r a)

abbrev Task (K : Type) (n r : ℕ) := Pack K n r × Wt (n+n) × Sq K r × Wt r
abbrev Seat (K : Type) (n r : ℕ) :=
  Mat K r n × Mat K r (n+r) × (Fin r → Fin (n+r)) × (Fin n → Fin (n+r)) × Wt r

def side (x : Task K n r) := dual (J x.1 x.2.2.1) (H x.1 x.2.2.1)
def pick (x : Task K n r) := Q.find (side x) (-mark x.2.1 x.2.2.2)

def seat (x : Task K n r) : Seat K n r :=
  let f := pick Q x
  (D x.1 x.2.2.1,dualNorm (side x) f,f,rest K (Nat.add_pos_left Q.pos _) f,x.2.2.2)

def task (A : Pack K n r) (z : Wt (n+n)) : Task K n r :=
  (A,z,T.lens.find A.2.1 (onRed z))

def prepare (A : Pack K n r) (z : Wt (n+n)) : Seat K n r := seat Q (task T A z)

abbrev Seat.Y (x : Seat K n r) := x.1
abbrev Seat.N (x : Seat K n r) := x.2.1
abbrev Seat.f (x : Seat K n r) := x.2.2.1
abbrev Seat.g (x : Seat K n r) := x.2.2.2.1
abbrev Seat.w (x : Seat K n r) := x.2.2.2.2

theorem prepare_ok (A : Pack K n r) (z : Wt (n+n)) :
    let v := prepare Q T A z
    ∃ M, Fit A z M v.w v.N v.f v.g ∧ v.Y = D A M := by
  let x := task T A z
  let p := mark z x.2.2.2
  have hf : ∀ e, Normalize.Sees (side x) (-p) (pick Q x) e := Q.ok _ _
  have hg := normalize hf (right_ok hf)
  exact ⟨x.2.2.1,⟨T.lens.ok _ _,hg,rest_ok K _ hg.inj⟩,rfl⟩

def taskCode : Build K (fun z : Pack K n r × Wt (n+n) => task T z.1 z.2) (1000*a) := by
  apply Build.limit
  · exact Build.pair (atom .fst) (Build.pair (atom .snd) ((Build.pair (atom .fst).proj₂.proj₁
      ((atom .snd).seq redWtCode)).seq T.lens.code))
  · have := T.base; ring_nf at *; omega

def yCode : Build K (fun x : Task K n r => D x.1 x.2.2.1) (30+2*a) := by
  apply Build.limit
  · exact Gauss.times T.back ((atom .snd).proj₂.proj₁.seq T.invert) (atom .fst).proj₂.proj₁
  · omega

def sideCode : Build K (fun x : Task K n r => side x) (3000*a) := by
  apply Build.limit
  · let j := Gauss.times T.front
       (atom (K:=K) (.fst (X:=Pack K n r) (Y:=Wt (n+n) × Sq K r × Wt r))).proj₁
       (atom .snd).proj₂.proj₁
    let h := (Build.pair (yCode T) (atom .fst).proj₂.proj₂).seq Wood.scaleCode
    exact (Build.pair (Gauss.turn j)
      (Gauss.turn (Gauss.minus (Gauss.times T.inner h j) eyeCode))).seq Wood.sideCode
  · have := T.base; ring_nf at *; omega

def pickCode : Build K (fun x : Task K n r => pick Q x) (5000*(t+a)) := by
  apply Build.limit
  · exact (Build.pair (sideCode T)
      (((Build.pair (atom .snd).proj₁ (atom .snd).proj₂.proj₂).seq markCode).seq negCode)).seq Q.code
  · have := Q.base; ring_nf at *; omega

def normCode : Build K (fun z : Mat K r (n+r) × (Fin r → Fin (n+r)) =>
    dualNorm z.1 z.2) (100*(t+a)) := by
  apply Build.limit
  · exact Gauss.times Q.mul (Normalize.minorCode.seq T.invert) (atom .fst)
  · have := Q.base; ring_nf at *; omega

def fee (n r t a : ℕ) := 30000*(t+a)+3000*(n+r+1)*(r+Ordering.levels (n+r)+1)
def prepareCode : Build K (fun z : Pack K n r × Wt (n+n) => prepare Q T z.1 z.2)
    (fee n r t a) := by
  apply Build.limit
  · apply Build.seq (p:=taskCode T) (g:=seat Q)
    exact Build.pair (yCode T) (Build.pair
      ((Build.pair (sideCode T) (pickCode Q T)).seq (normCode Q T))
      (Build.pair (pickCode Q T)
        (Build.pair ((pickCode Q T).seq (restCode (Nat.add_pos_left Q.pos _)))
          (atom .snd).proj₂.proj₂)))
  · have := T.base; unfold fee; ring_nf at *; omega

end WLMI.Copanel
end

/-! # Reading the dictionary from the complement -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Matrix Function Gauss Skin WLMI.Flag Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n r k h l t a b L : ℕ} {X : Type}
  {Y : Mat K r n} {z : Wt (n+n)} {A : Pack K n r} {M : Sq K r} {N : Mat K r (n+r)}
  {w : Wt r} {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}

def westCode : Build K (@west n r) (10+200*n) := by
  apply Build.limit
  · apply Build.table
    refine' (casesS (K:=K) (p:=fun z : (Fin n → Fin (n+r)) × Fin n =>
        (slot n r).symm (z.1 z.2))
      (f:=fun _ i => Option.some (tag0 i)) (g:=fun _ _ => none) _ _ _).equal _
    rotate_left 3
    · exact (Build.read (atom .fst) (atom .snd)).seq (atom .separate)
    · unfold tag0; chrom
    · exact atom .nil
    · intro z; unfold west; cases (slot n r).symm (z.1 z.2) <;> rfl
  · norm_num; omega

def eastCode : Build K (@east n r) (1000*(n+r+1)*(r+1)) := by
  apply Build.limit
  · apply share (p:=whichCode) (g:=fun (_ : Fin r → Fin (n+r)) v j =>
      if v (lo r j) then none else Option.some (tag0 j))
    apply Build.table
    apply branch
    · exact Build.read (atom .fst).proj₂ ((atom .snd).seq (loV r))
    · exact atom .nil
    · unfold tag0; chrom
  · norm_num; ring_nf; omega

def locateAll : Build K (@Wood.position r n) (600*(n+1)*(r+1)) := by
  apply Build.limit
  · apply Build.table; unfold Wood.position
    apply locateCode
    · apply Build.table; scalar
    · scalar
  · ring_nf; omega

def pull (_f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r))
    (N : Mat K r (n+r)) (a : Lab (n+r) r) :=
  Matrix.of (fun i j => ((a j).map fun k => -N k (g i)).getD (if g i=j then 1 else 0))

abbrev DictIn (K : Type) (n r : ℕ) :=
  Mat K r (n+r) × (Fin r → Fin (n+r)) × (Fin n → Fin (n+r))

def kneg {f : X → K} (p : Build K f t) : Build K (fun x => -f x) (2+t+1+2) :=
  (ksub (atom .kzero) p).equal fun _ => zero_sub _

def dictionaryCode : Build K (fun z : DictIn K n r => dictionary z.1 z.2.1 z.2.2)
    (2000*(n+r+1)^2) := by
  apply Build.limit
  · apply share (f:=fun z : DictIn K n r => Wood.position z.2.1)
      (g:=fun z a => pull z.2.1 z.2.2 z.1 a)
    · exact (atom .snd).proj₁.seq locateAll
    · apply fill
      simp only [pull,of_apply]
      apply getD
      · apply mapO
        · scalar
        · apply kneg; apply Gauss.cell <;> scalar
      · apply Build.cond
        · scalar
        · exact atom .kone
        · exact atom .kzero
  · norm_num; ring_nf; omega

def splitCode : Build K (fun z : DictIn K n r =>
    (blue z.1 z.2.1 z.2.2,second z.1 z.2.1 z.2.2)) (3000*(n+r+1)^2) := by
  apply Build.limit
  · exact dictionaryCode.seq Wood.edgesCode
  · ring_nf; omega

def colorsCode : Build K (fun z : Sq K n × Sq K n => (fun i e =>
    if (untag e).2 then z.2 i (untag e).1 else z.1 i (untag e).1 : Tab K n (n+n)))
    (600*(n+1)^2) := by
  apply Build.limit
  · apply Build.table; apply Build.table
    apply branch
    · chrom
    · apply Gauss.cell <;> chrom
    · apply Gauss.cell <;> chrom
  · norm_num; ring_nf; omega

variable (B : MM.Product K n n r b)

def tableCode : Build K (fun z : Seat K n r => table z.Y z.N z.f z.g)
    (10000*(n+r+1)^2+b) := by
  apply Build.limit
  · apply Build.seq (q:=colorsCode)
      (f:=fun z : Seat K n r => (blue z.N z.f z.g,second z.N z.f z.g * z.Y))
    let c : Build K (fun z : Seat K n r => (blue z.N z.f z.g,second z.N z.f z.g))
        (100+3000*(n+r+1)^2) := by
      apply Build.limit
      · apply Build.seq (q:=splitCode) (f:=fun z : Seat K n r => (z.N,z.f,z.g))
        unfold Seat.N Seat.f Seat.g; scalar
      · omega
    exact Build.pair c.proj₁ (Gauss.times B c.proj₂ (atom .fst))
  · ring_nf; omega

def pairCode : Build K (fun z : Seat K n r => pair z.Y z.N z.f z.g)
    (15000*(n+r+1)^2+b) := by
  apply Build.limit
  · exact Build.pair (Build.pair (tableCode B) ((atom .snd).proj₂.proj₂.proj₁.seq westCode))
      (Build.pair partitionCode ((atom .snd).proj₂.proj₁.seq eastCode))
  · ring_nf; omega

end WLMI.Copanel
end

/-! # A charged start for a digit from the previous group prices -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Matrix Function Gauss Skin WLMI.Flag Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n r k h l t a b L : ℕ} {X : Type}
  {Y : Mat K r n} {z : Wt (n+n)} {A : Pack K n r} {M : Sq K r} {N : Mat K r (n+r)}
  {w : Wt r} {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
variable (Q : Select K n r t) (T : Skin.Kit K n r a)
open Layer
variable (B : MM.Product K n n r b)

def netCode : Build K (fun z : Wt (n+n) × Wt n => net z.1 z.2) (10+n*200) := by
  apply Build.limit
  · unfold net
    apply Build.table; chrom
  · ring_nf; omega

def zeroedCode : Build K (fun _ : X => zeroed n) (100+n*50) := by
  apply Build.limit
  · unfold zeroed
    apply Build.pair
    · exact Build.table (natural _)
    · exact Build.pair (Build.table (natural _)) (Build.table (natural _))
  · ring_nf; omega

abbrev Input (K : Type) (n r : ℕ) := Pack K n r × Wt n × Wt (n+n)

def start (z : Wt (n+n)) (y : Wt n) (v : Seat K n r) :=
  warm v.Y v.N v.f v.g (scores z v.w v.g) y z

def setUp (x : Input K n r) :=
  let y := double x.2.1
  let z := net x.2.2 y
  start z y (prepare Q T x.1 z)

theorem setUp_ok {u : Wt (n+n)} {y : Wt n} {s : Finset (Fin (n+n))}
    (hs : Mild A u y s) (hz : Next u z) :
    let v := setUp Q T (A,y,z)
    Budget (front (view A)) (partition K n) z (net z (double y)) v s (11*r) ∧
    v.tab.2.1 = partition K n ∧ defect v.tab ≤ r := by
  obtain ⟨M,h,he⟩ := prepare_ok Q T A (net z (double y))
  simp only [setUp,start,he]
  exact ⟨budget hs hz h,rfl,h.few⟩

def startCode : Build K (fun z : Wt (n+n) × Wt n × Seat K n r =>
    start z.1 z.2.1 z.2.2) (20000*(n+r+1)^2+b) := by
  apply Build.limit
  · unfold start warm
    apply Build.pair
    · apply Build.pair
      · exact (atom .snd).proj₂.seq (pairCode B)
      · apply Build.pair
        · exact Build.pair ((Build.pair (atom .fst)
            (Build.pair (atom .snd).proj₂.proj₂.proj₂.proj₂.proj₂
              (atom .snd).proj₂.proj₂.proj₂.proj₂.proj₁)).seq scoresCode) (atom .snd).proj₁
        · exact zeroedCode
    · scalar
  · ring_nf; omega

def setFee (n r t a b : ℕ) := 30000*(n+r+1)^2+b+fee n r t a

def setCode : Build K (setUp Q T) (setFee n r t a b) := by
  let h : Build K (fun z : Input K n r => net z.2.2 (double z.2.1)) (100+n*300) := by
    apply Build.limit
    · exact (Build.pair (atom .snd).proj₂ ((atom .snd).proj₁.seq doubleCode)).seq netCode
    · omega
  apply Build.limit
  · exact (Build.pair h (Build.pair ((atom .snd).proj₁.seq doubleCode)
      ((Build.pair (atom .fst) h).seq (prepareCode Q T)))).seq (startCode B)
  · unfold setFee; ring_nf; omega

def headerPrice (K : Type) [Field K] [DecidableEq K] (hn : 0 < n) (x : Portal.Header n) :=
  x.y ∘ places K hn x.labs.2

theorem header_ok {u : Wt (n+n)} {v : Config K n (n+n)}
    (ho : Ordered (front (view A)) (partition K n) u v)
    (hf : defect v.tab = 0) (hn : 0 < n) :
    headerPrice K hn (Portal.head v) = groupPrice v := by
  unfold headerPrice groupPrice
  erw [places_ok (packed ho hf) hn]
  rfl

def priceCode (hn : 0 < n) :
    Build K (headerPrice K hn) (3000*(n+1)*(Ordering.levels n+1)) := by
  apply Build.limit
  · apply share (f:=fun x : Portal.Header n => places K hn x.labs.2)
      (g:=fun x v i => x.y (v i))
    · exact (atom .fst).proj₂.seq (placesCode hn)
    · apply Build.table; unfold Portal.Header.y; scalar
  · ring_nf; omega

end WLMI.Copanel
end

/-! # One scaling step for a family with red rank at most r -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Skin WLMI.Flag Model Model.Build Layer LV
variable {K : Type} [Field K] [DecidableEq K] {n r k h l t a b N j : ℕ}
  {A : Pack K n r} {u z w : Wt (n+n)} {y : Wt n} {s : Finset (Fin (n+n))} {ρ : ℝ}
  (Q : Select K n r t) (T : Skin.Kit K n r a) (B : MM.Product K n n r b)
  (G : Three.Gear n N h k) (J : Spine.Kit K n h) (M : Spine.Motor K n r h l)

def arrange : Build K (fun x : Input K n r => (x.2.2,redPanel Q x.1,setUp Q T x))
    (100+6000*(t+a)+setFee n r t a b) := by
  apply Build.limit
  · exact Build.pair (atom .snd).proj₂ (Build.pair ((atom .fst).seq (redCode Q T)) (setCode Q T B))
  · omega

def pass : Jet K (Input K n r) (Portal.Header n) :=
  (Spine.digit G J M).input (arrange Q T B)

def time (t a b k : ℕ) := 103+6000*(t+a)+setFee n r t a b+Spine.minutes M k

theorem pass_ok (hs : Mild A u y s) (hz : Next u z) :
    ∃ v : Config K n (n+n), Ordered (front (view A)) (partition K n) z v ∧
      defect v.tab = 0 ∧ (pass Q T B G J M).Gives l (A,y,z)
        (Spine.danger n N) (time M t a b k) (fun x => x = Portal.head v) := by
  obtain ⟨hb,hp,hr⟩ := setUp_ok Q T hs hz
  obtain ⟨ho,hf,_⟩ := Layer.digit J.race hb
  refine ⟨_,ho,hf,?_⟩
  have hg := Spine.digit_ok G J.race J M hb (panel_ok Q A) hp hr
  exact (Jet.Gives.input (arrange Q T B) (x:=(A,y,z)) hg).loosen (by unfold time; omega) le_rfl

end WLMI.Copanel
end
