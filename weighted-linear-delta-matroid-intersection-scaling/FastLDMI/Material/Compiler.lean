import FastLDMI.Material.Shape

/-!
# Costed compiler for one chunk

The offset is incremented by the instruction width. A many-row
update uses the corresponding consecutive interval of scratch
space. Even an empty many-row instruction costs only a constant.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {a : ℕ} {h : m ≤ n} {v : Instruction K m} {xs ys : Program K m}

def push (h : m ≤ n) (a : ℕ) (tail : List (Event K n)) :
    Instruction K m → Result (List (Event K n))
  | .add w => ⟨.write (insertInk h w)::tail,1+3+2+3+1+1⟩
  | .ordinary i r z =>
    let y := tabulate (Bound.given n) fun j =>
      ⟨(firstAxes h).extend r j,1+1+1+1+2+1⟩
    let u := tabulate (Bound.given n) fun j =>
      ⟨embedZone h z j,1+1+1+1+2+1⟩
    ⟨.fan ⟨Fin.castLE h i,y.value,u.value,false⟩::tail,
      1+3+1+y.cost+1+u.cost+1+1+4+1+1⟩
  | .many k g R =>
    if e : a+k ≤ n then
      let t := tabulate (Bound.given k) fun i => ⟨reserve a e i,1+1+1⟩
      let u := prepare (firstAxes h) t.value g R tail
      ⟨u.value,1+3+1+1+1+1+t.cost+1+u.cost⟩
    else ⟨tail,1+3+1+1+1+1⟩

theorem push_spec (h : m ≤ n) (tail : List (Event K n)) (e : a+v.width ≤ n) :
    (push h a tail v).value = expand h a v ++ tail ∧
    (push h a tail v).cost ≤ 256*((n+1)*v.width+1) := by
  cases v with
  | add w => exact ⟨rfl,by simp [push,Instruction.width]⟩
  | ordinary i r z =>
    simp only [push,tabulate_uniform,Instruction.width]
    refine ⟨rfl,?_⟩
    unfold loopCost
    omega
  | many k g R =>
    change a+k ≤ n at e
    simp only [push,expand,dif_pos e,tabulate_uniform,prepare_eq,Instruction.width]
    refine ⟨trivial,?_⟩
    unfold prepareCost emitCost rowCost loopCost
    nlinarith

def encode (h : m ≤ n) (a : ℕ) : Program K m → Result (List (Event K n))
  | [] => ⟨[],1+1⟩
  | v::xs =>
    let z := encode h (a+v.width) xs
    let y := push h a z.value v
    ⟨y.value,1+1+3+1+1+z.cost+1+y.cost⟩

def encoding (n : ℕ) (xs : Program K m) := 2+264*xs.length+256*(n+1)*width xs

theorem encode_spec (h : m ≤ n) (e : a+width xs ≤ n) :
    (encode h a xs).value = compile h a xs ∧ (encode h a xs).cost ≤ encoding n xs := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,by simp [encode,encoding,width]⟩
  | cons v xs ih =>
    change a+(v.width+width xs) ≤ n at e
    obtain ⟨u,t⟩ := ih (a:=a+v.width) (by omega)
    obtain ⟨b,k⟩ := push_spec h (compile h (a+v.width) xs) (a:=a) (v:=v) (by omega)
    simp only [encode,u,b,compile]
    refine ⟨trivial,?_⟩
    unfold encoding width at t ⊢
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    nlinarith

end
end FastLDMI.Material
