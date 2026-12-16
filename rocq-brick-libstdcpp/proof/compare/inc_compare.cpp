/**
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 */

// Driver for the specifications in this directory: cpp2v only keeps what is
// reachable from this file, so it must use everything that they rely on.
#include <compare>

void use_strong(std::strong_ordering o) {}
void use_weak(std::weak_ordering o) {}
void use_partial(std::partial_ordering o) {}
using std::is_eq;
using std::is_gt;
using std::is_lt;
