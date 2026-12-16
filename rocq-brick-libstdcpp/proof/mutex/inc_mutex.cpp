/**
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 */

// Driver for the specifications in this directory: cpp2v only keeps what is
// reachable from this file, so it must use everything that they rely on.
#include <mutex>
#include <shared_mutex>

template class std::lock_guard<std::mutex>;
template class std::lock_guard<std::recursive_mutex>;
template class std::lock_guard<std::shared_mutex>;
template class std::lock_guard<std::unique_lock<std::mutex>>;
template class std::unique_lock<std::mutex>;
template class std::unique_lock<std::recursive_mutex>;
template class std::scoped_lock<std::mutex, std::mutex>;
