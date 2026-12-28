import GMP.Near.Typed.Channels

/-!
# Dense scalar addresses

The mixed-radix address stores a constant number of fields. Its
range is exactly the number of array cells allocated by the builder.
-/

namespace GMP.Near.Typed

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Route GMP.Near.Sample GMP.Near.Virtual

def capacity (x : Frame) := x.a.size*5*37*(x.D+1)*34*2*128

def ordinal (D : ℕ) (q : Code) :=
  ((q.1*5+q.2.1)*37+q.2.2.1)*(D+1)+q.2.2.2

def position (D : ℕ) (u : Vertex) (j : ℕ) :=
  ((ordinal D u.1*34+u.2.1)*2+u.2.2.toNat)*128+j+1

def root (x : Frame) (u : Vertex) := position x.D u 0

def decode (D i : ℕ) : Vertex × ℕ :=
  let t := i-1
  let s := t/128
  let r := s/2
  let h := r/34
  let m := h/(D+1)
  let v := m/37
  (((v/5,v%5,m%37,h%(D+1)),r%34,decide (s%2 = 1)),t%128)

def Fits (x : Frame) (v : Vertex) :=
  v.1.1 < x.a.size ∧ v.1.2.1 < 5 ∧ v.1.2.2.1 < 37 ∧ v.1.2.2.2 ≤ x.D ∧ v.2.1 < 34

def large (q : Vertex) := 32 ≤ q.2.1

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

def capFormula : Formula F capacity := by fixed_formula
def posFormula : Formula F (fun z : ℕ × Vertex × ℕ => position z.1 z.2.1 z.2.2) := by
  fixed_formula
def rootFormula : Formula F (fun z : Frame × Vertex => root z.1 z.2) := by fixed_formula
def decodeFormula : Formula F (fun z : Token => decode z.1 z.2) := by fixed_formula

end Syntax

variable {x : Frame} {u v : Vertex} {D R K i j : ℕ} {p : Code} {b : Bool}

theorem Fits.valid (fit : Fits x u) (lt : j < 128) : Valid (capacity x) (position x.D u j) := by
  obtain ⟨a,t,k,d,m⟩ := fit
  have p := Jump.pair_lt (Jump.pair_lt a t) k
  have q := Jump.pair_lt (Jump.pair_lt p (Nat.lt_succ_of_le d)) m
  have r := Jump.pair_lt q (Bool.toNat_lt u.2.2)
  exact ⟨Nat.succ_pos _,Jump.pair_lt r lt⟩

theorem Fits.root (fit : Fits x u) : Valid (capacity x) (Typed.root x u) :=
  fit.valid (by decide)

theorem split {p d v : ℕ} (lt : v < d) : (p*d+v)/d = p ∧ (p*d+v)%d = v :=
  (Nat.div_mod_unique (Nat.zero_lt_of_lt lt)).mpr ⟨by ac_rfl,lt⟩

theorem Fits.decode (fit : Fits x u) (lt : j < 128) :
    Typed.decode x.D (position x.D u j) = (u,j) := by
  obtain ⟨⟨v,m,k,d⟩,b,t⟩ := u
  obtain ⟨_,tag,scale,steps,bits⟩ := fit
  have e₁ := split (p := v) (show m < 5 from tag)
  have e₂ := split (p := v*5+m) (show k < 37 from scale)
  have e₃ := split (p := (v*5+m)*37+k) (Nat.lt_succ_of_le (show d ≤ x.D from steps))
  have e₄ := split (p := ((v*5+m)*37+k)*(x.D+1)+d) (show b < 34 from bits)
  have e₅ := split (p := (((v*5+m)*37+k)*(x.D+1)+d)*34+b) (Bool.toNat_lt t)
  have e₆ := split (p := ((((v*5+m)*37+k)*(x.D+1)+d)*34+b)*2+t.toNat) lt
  simp only [Typed.decode,position,ordinal,Nat.add_sub_cancel,e₆.1,e₆.2,e₅.1,e₅.2,
    e₄.1,e₄.2,e₃.1,e₃.2,e₂.1,e₂.2,e₁.1,e₁.2]
  cases t <;> rfl

theorem unpack (hi : Valid (capacity x) i) :
    Fits x (decode x.D i).1 ∧ (decode x.D i).2 < 128 ∧
      position x.D (decode x.D i).1 (decode x.D i).2 = i := by
  let t := i-1
  let s := t/128
  let r := s/2
  let h := r/34
  let m := h/(x.D+1)
  let v := m/37
  have lt : t < capacity x := by unfold t; omega
  have s' := (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr lt
  have r' := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr s'
  have h' := (Nat.div_lt_iff_lt_mul (by decide : 0 < 34)).mpr r'
  have m' := (Nat.div_lt_iff_lt_mul (Nat.succ_pos x.D)).mpr h'
  have v' := (Nat.div_lt_iff_lt_mul (by decide : 0 < 37)).mpr m'
  have u' := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr v'
  refine ⟨⟨u',Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos x.D)),Nat.mod_lt _ (by decide)⟩,
    Nat.mod_lt _ (by decide),?_⟩
  have reconstruction (n d : ℕ) : n/d*d+n%d = n := by
    rw [Nat.mul_comm,Nat.div_add_mod]
  have bit : (decide (s%2 = 1)).toNat = s%2 := by
    have choices : s%2 = 0 ∨ s%2 = 1 := by omega
    rcases choices with eq|eq <;> simp [eq]
  change (((((v/5*5+v%5)*37+m%37)*(x.D+1)+h%(x.D+1))*34+r%34)*2+
    (decide (s%2 = 1)).toNat)*128+t%128+1 = i
  rw [bit,reconstruction v 5]
  unfold v
  rw [reconstruction m 37]
  unfold m
  rw [reconstruction h (x.D+1)]
  unfold h
  rw [reconstruction r 34]
  unfold r
  rw [reconstruction s 2]
  unfold s
  rw [reconstruction t 128]
  exact Nat.sub_add_cancel hi.1

theorem good_fits (h : Route.Ready x R K) (g : Good x p) (lt : i < 34) :
    Fits x (p,i,b) := by
  refine ⟨g.live.bound,?_,Nat.lt_succ_of_le g.scale,?_,lt⟩
  · cases g <;> simp [full,term,band,spine,relay]
  cases g with
  | full => exact Nat.zero_le _
  | @term v d _ _ => exact (Bool.toNat_lt d).le.trans h.base
  | band a | spine a _ => exact a.high
  | relay a => exact a.high

theorem Ordinary.fit (g : Ordinary x u) (h : Route.Ready x R K) : Fits x u :=
  good_fits h g.1 (g.2.trans (by decide))

theorem root_inj (u' : Fits x u) (v' : Fits x v) (eq : root x u = root x v) : u = v := by
  have du := u'.decode (j := 0) (by decide)
  unfold root at eq
  rw [eq,v'.decode (by decide)] at du
  exact (congrArg Prod.fst du).symm

end GMP.Near.Typed
