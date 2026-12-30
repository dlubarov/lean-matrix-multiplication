import Binary425Exact.LineEnum

/-! # Check all completions of the twenty-five possible first pairs -/

set_option autoImplicit false
namespace LineEnum425

def visits : ℕ → ℕ → ℕ
  | 0,_ | _,0 => 1
  | n+1,r+1 => visits n r + visits n (r+1)

theorem count : seeds.length = 25 ∧
    (seeds.map (fun p => visits (tail p.2).length 2)).sum = 2223 := by decide +kernel

set_option maxHeartbeats 280000000 in
set_option maxRecDepth 4096 in
theorem checked : seeds.all (fun p => visit (tail p.2) 2 [p.1,p.2]) = true := by
  decide +kernel

end LineEnum425
