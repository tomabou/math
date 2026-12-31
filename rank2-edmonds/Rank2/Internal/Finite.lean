import Rank2.Internal.Peek

/-! Use the index alphabet of a finite field to simulate an arithmetic
program in any characteristic.  The only precomputed arrays are the four
elementary operation tables and a zero test. Their entire size is charged,
including address literals. This is useful for exact Boolean products. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Finite
open Code Run

variable {A B : Wire} {K L : Type} [Field K] [Field L] [DecidableEq L] [Fintype L]

abbrev Bank (L : Type) := Both (Table L Flag) (Table (Fin 4) (Table L (Table L (Addr L))))

def key : Arith → Fin 4
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3

def operation (i : Fin 4) : Arith :=
  if i = 0 then .add else if i = 1 then .sub else if i = 2 then .mul else .div

@[simp] theorem lookup (o : Arith) : operation (key o) = o := by cases o <;> rfl

def bank (L : Type) [Field L] [DecidableEq L] (K : Type) : Bank L K :=
  (fun i => decide (i = 0), fun o a b => (operation o).eval a b)

def load (L : Type) [Field L] [DecidableEq L] [Fintype L] : Code A (Bank L) :=
  .pair (.tab (fun i => .flag (decide (i = 0))))
    (.tab (fun j => .tab fun a => .tab fun b => .addr ((operation j).eval a b)))

def price (n : ℕ) := n*3+4*(n*(n*3+2)+2)

theorem load_ok [DecidableEq K] (L : Type) [Field L] [DecidableEq L] [Fintype L]
    (g : Gauge K) (x : A K) :
    Cost g (load L) x (bank L K) (price (Fintype.card L)) 0 :=
  (Cost.table (I := L) (B := Flag) (v := fun i => decide (i = 0))
    (fun _i => Cost.flag g x _)).pair
    (Cost.table (I := Fin 4) (B := Table L (Table L (Addr L)))
      (v := fun o a b => (operation o).eval a b)
      (fun j => Cost.table (I := L) (B := Table L (Addr L))
        (v := fun a b => (operation j).eval a b)
        (fun a => Cost.table (I := L) (B := Addr L)
          (v := fun b => (operation j).eval a b) (fun _b => Cost.addr g x _))))

@[reducible] def replace (L : Type) : Wire → Wire
  | .field => Addr L
  | .fixed ι => .fixed ι
  | .prod a b => .prod (replace L a) (replace L b)
  | .table ι a => .table ι (replace L a)

def put (K : Type) : (A : Wire) → A L → (replace L A) K
  | .field, a => a
  | .fixed _, a => a
  | .prod a b, x => (put K a x.1,put K b x.2)
  | .table _ a, v => fun i => put K a (v i)

omit [Field L] [DecidableEq L] [Fintype L] in
@[simp] theorem low (g : Gauge K) (A : Wire) (u : A L) :
    Low g 0 (replace L A) (put K A u) := by
  induction A with
  | field => trivial
  | fixed => trivial
  | prod a b ha hb => exact ⟨ha u.1,hb u.2⟩
  | table ι a ha => exact fun i => ha (u i)

omit [Field L] [DecidableEq L] [Fintype L] in
theorem put_set {ι : Type} [DecidableEq ι] (K : Type) (v : ι → B L) (i : ι) (z : B L) :
    put K (Table ι B) (Function.update v i z) =
      Function.update (put K (Table ι B) v) i (put K B z) := by
  funext j
  by_cases h : j = i <;> simp [put,h]

abbrev Routine (L : Type) (A B : Wire) := Code (Both (Bank L) (replace L A)) (replace L B)

def compile (L : Type) [Field L] [Fintype L] :
    {A B : Wire} → Code A B → Routine L A B
  | _, _, .arg => .snd
  | _, _, .fst => .seq .snd .fst
  | _, _, .snd => .seq .snd .snd
  | _, _, .seq p q => .seq (.pair .fst (compile L p)) (compile L q)
  | _, _, .keep p q => .seq (.pair .fst (.pair .snd (compile L p))) (compile L q)
  | _, _, .pair p q => .pair (compile L p) (compile L q)
  | _, _, .lit b => .addr (if b then (1 : L) else 0)
  | _, _, .op o p q =>
    .read (.read (.atIdx (.seq .fst .snd) (key o)) (compile L p)) (compile L q)
  | _, _, .isZero p => .read (.seq .fst .fst) (compile L p)
  | _, _, .flag b => .flag b
  | _, _, .cond b p q => .cond (compile L b) (compile L p) (compile L q)
  | _, _, .number n => .number n
  | _, _, .plus a b => .plus (compile L a) (compile L b)
  | _, _, .minus a b => .minus (compile L a) (compile L b)
  | _, _, .le a b => .le (compile L a) (compile L b)
  | _, _, @Code.addr _ _ _ a => .addr a
  | _, _, .toNat p => .toNat (compile L p)
  | _, _, .bounded p d => .bounded (compile L p) d
  | _, _, .read v i => .read (compile L v) (compile L i)
  | _, _, @Code.write _ _ _ _ v i x => .write (compile L v) (compile L i) (compile L x)
  | _, _, @Code.tab _ _ _ _ f => .tab (fun i => compile L (f i))

end Rank2.Internal.Finite
