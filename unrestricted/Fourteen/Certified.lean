module
public import Check14.Keys
meta import Check14.Keys
@[expose] public section
namespace Fourteen.Search

set_option maxHeartbeats 8000000 in
theorem certified : (tables 2).all (fun h => (jobs h).all certify) = true := by
  native_decide
end Fourteen.Search
